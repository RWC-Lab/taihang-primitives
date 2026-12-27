/****************************************************************************
 * @file      bullet_proof_plus_plus.cpp
 * @brief     Aggregated Bulletproofs++ range argument.
 *
 * Equation numbers refer to Section 5 of
 * Notes on BulletProofs++ Range Proofs (ePrint 2026/2648).
 * The single-value argument uses the same circuit with M = 1.
 *****************************************************************************/

#include <taihang/zkp/range_proofs/bullet_proof_plus_plus.hpp>

#include <openssl/bn.h>
#include <openssl/obj_mac.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <istream>
#include <limits>
#include <locale>
#include <ostream>
#include <span>
#include <sstream>
#include <stdexcept>
#include <utility>

#include <taihang/common/check.hpp>
#include <taihang/common/config.hpp>

namespace taihang::zkp::range_proofs::bulletproof_plus_plus {
namespace {

using ScalarVector = std::vector<ZnElement>;
using detail::Blinding;
using detail::FirstRound;
using detail::Opening;
using detail::kLinearLength;
using detail::valid_parameters;
using norm_linear::detail::Transcript;

constexpr unsigned kDigitBits = 4;
constexpr std::size_t kBase = 1u << kDigitBits;

// Exponents of T in the seven nonconstant entries of c(T), Eq. (24).
constexpr std::array<int, kLinearLength - 1> kExponents = {-1, 1, 2, 3, 5, 6, 7};

std::size_t norm_length(std::size_t bits, std::size_t count) {
    // Eq. (20). The first fifteen coordinates of n_O hold m_1,...,m_15.
    // Leave space for the linear generators and the final MSM.
    if (bits < kDigitBits || bits > 64 || bits % kDigitBits != 0 || !count ||
        count > (ScalarVector().max_size() / 4) / (bits / kDigitBits)) {
        return 0;
    }
    return std::bit_ceil(std::max(kBase, count * (bits / kDigitBits)));
}

bool valid_point(const ECPoint& p, const ECGroup* group) {
    return p.group_ctx == group && p.pt_ptr && p.is_on_curve();
}

} // namespace

// The input commitment uses g = H_0 for randomness and h = u for the value.
// These identifications let V_i enter the norm commitment directly.
bool detail::valid_parameters(const PublicParameters& pp, std::size_t count) {
    const auto* group = pp.group_ctx.get();
    const auto capacity = norm_length(pp.range_bits, pp.max_aggregation);
    return group && pp.ring_ctx && pp.ring_ctx->element_byte_len == 32 &&
           pp.curve_id == NID_X9_62_prime256v1 &&
           pp.curve_id == group->curve_id && pp.ring_ctx->modulus == group->order &&
           capacity && count && count <= pp.max_aggregation &&
           pp.norm.group_ctx == pp.group_ctx && pp.norm.ring_ctx == pp.ring_ctx &&
           pp.norm.curve_id == pp.curve_id && pp.norm.vector_g.size() == capacity &&
           pp.norm.vector_h.size() == kLinearLength &&
           valid_point(pp.g, group) && valid_point(pp.h, group) &&
           valid_point(pp.norm.u, group) && valid_point(pp.norm.vector_h[0], group) &&
           !pp.g.is_at_infinity() && !pp.h.is_at_infinity() && pp.g != pp.h &&
           pp.g == pp.norm.vector_h[0] && pp.h == pp.norm.u;
}

bool detail::FirstRound::initialize(const PublicParameters& pp, const Proof& proof) {
    parameters = nullptr;
    argument = nullptr;
    if (!valid_parameters(pp, pp.max_aggregation) ||
        !valid_point(proof.c_l, pp.group_ctx.get()) ||
        !valid_point(proof.c_o, pp.group_ctx.get())) {
        return false;
    }
    std::ostringstream bases, commitments;
    bases << pp.g << pp.h;
    commitments << proof.c_l << proof.c_o;
    encoded_bases = std::move(bases).str();
    encoded_commitments = std::move(commitments).str();
    points.clear();
    points.reserve(4);
    for (const auto* point : {&pp.g, &pp.h, &proof.c_l, &proof.c_o}) {
        points.push_back(*point);
    }
    ring = pp.ring_ctx.get();
    range_bits = pp.range_bits;
    max_aggregation = pp.max_aggregation;
    parameters = &pp;
    argument = &proof;
    return true;
}

bool detail::FirstRound::matches(const PublicParameters& pp, const Proof& proof) const {
    // The prover fills C_R and C_S in the second round. 
    // Only the four points already included in the first challenge must retain their original values.
    if (parameters != &pp || argument != &proof || points.size() != 4 ||
        pp.group_ctx.get() != points.front().group_ctx || pp.ring_ctx.get() != ring ||
        pp.range_bits != range_bits || pp.max_aggregation != max_aggregation ||
        encoded_bases.size() != 2 * pp.group_ctx->get_point_byte_len()) {
        return false;
    }
    const std::array<const ECPoint*, 4> current{&pp.g, &pp.h, &proof.c_l, &proof.c_o};
    for (std::size_t i = 0; i < points.size(); ++i) {
        const auto& point = *current[i];
        if (!point.pt_ptr || point.group_ctx != points[i].group_ctx || point != points[i]) {
            return false;
        }
    }
    return true;
}

namespace {

bool valid_bases(const PublicParameters& pp, std::size_t count) {
    if (!valid_parameters(pp, count)) {
        return false;
    }
    const auto length = norm_length(pp.range_bits, count);
    const auto base = [&](const ECPoint& point) {
        return valid_point(point, pp.group_ctx.get()) && !point.is_at_infinity();
    };
    const auto& norm = pp.norm;
    return std::all_of(norm.vector_g.data(), norm.vector_g.data() + length, base) &&
           std::all_of(norm.vector_h.begin() + 1, norm.vector_h.end(), base);
}

bool canonical(const ZnElement& x, const PublicParameters& pp) {
    return x.ring_ctx == pp.ring_ctx.get() && x.value.bn_ptr &&
           x.value.is_non_negative() && x.value < pp.ring_ctx->modulus;
}

bool valid_opening(const PublicParameters& pp, const Opening& opening) {
    const auto valid = [&](const ZnElement& x) { return canonical(x, pp); };
    return std::all_of(opening.n.begin(), opening.n.end(), valid) &&
           std::all_of(opening.r.begin(), opening.r.end(), valid);
}

// With no column weights each row contains a single value of weight one.
bool valid_rows(const PublicParameters& pp, std::size_t count, const ScalarVector& weights) {
    const auto block = std::max<std::size_t>(1, weights.size());
    if (!count || count > pp.max_aggregation / block || !valid_parameters(pp, count * block)) {
        return false;
    }
    return std::all_of(weights.begin(), weights.end(), [&](const ZnElement& w) {
        return canonical(w, pp) && !w.value.is_zero();
    });
}

// The selection argument uses the whole circuit. 
// For the interval [1, 2^b), the same weights apply to the second row of values v_j - 1.
std::size_t selected_rows(const PublicParameters& pp, const ScalarVector& weights) {
    if (weights.empty() || pp.max_aggregation % weights.size() != 0) {
        return 0;
    }
    const auto count = pp.max_aggregation / weights.size();
    return count <= 2 && valid_rows(pp, count, weights) ? count : 0;
}

bool valid_statement(const PublicParameters& pp, const Statement& statement,
                     const ScalarVector& weights) {
    const auto& v = statement.commitments;
    return valid_rows(pp, v.size(), weights) &&
           std::all_of(v.begin(), v.end(), [&](const ECPoint& point) {
               return valid_point(point, pp.group_ctx.get());
           });
}

std::ostringstream transcript_for(const PublicParameters& pp, const Statement& statement,
                                  std::string_view context) {
    // The version fixes the derived bases.
    // Bind both caller-supplied bases and the actual number of commitments,
    // independently of capacity.
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << "taihang/bulletproof-plus-plus/v1/P-256/" << pp.range_bits << '/'
               << statement.commitments.size() << '/' << context.size() << '/'
               << context << pp.g << pp.h;
    for (const auto& point : statement.commitments) {
        transcript << point;
    }
    return transcript;
}

struct Challenges {
    ZnElement alpha;
    ZnElement rho;
    ZnElement lambda;
    ZnElement beta;
    ZnElement delta;
};

// C_L fixes the digits and C_O fixes their multiplicities.
// The same alpha is used for every digit in all rows.
ZnElement reciprocal_challenge(Transcript& transcript, const Proof& proof,
                               const FirstRound* first) {
    if (first) {
        transcript.stream << first->commitments();
    } else {
        transcript.stream << proof.c_l << proof.c_o;
    }
    return transcript.challenge("alpha", kBase - 1);
}

Challenges circuit_challenges(Transcript& transcript, const Proof& proof, const ZnElement& alpha) {
    // Only after committing to the reciprocals in C_R do
    // both parties derive the weights of the norm and the linear constraints.
    transcript.stream << proof.c_r;
    return {alpha, transcript.challenge("rho"), transcript.challenge("lambda"),
            transcript.challenge("beta"), transcript.challenge("delta")};
}

// The challenge excludes the sixteen poles, independently of the prover's actual digits.
// The verifier can append the other denominators before the batch inversion.
template <std::size_t N = kBase>
std::array<ZnElement, N> digit_denominators(const ZnElement& alpha) {
    static_assert(N >= kBase);
    std::array<ZnElement, N> values;
    const auto one = alpha.ring_ctx->get_one();
    values[0] = alpha;
    for (std::size_t j = 1; j < kBase; ++j) {
        values[j] = values[j - 1] + one;
    }
    return values;
}

// Montgomery's trick. 
// At step i the accumulator is the inverse of the product through i. 
// The preceding prefix leaves just 1 / values[i].
template <std::size_t N>
std::array<ZnElement, N> batch_invert(const std::array<ZnElement, N>& values,
                                      ZnElement* divisor = nullptr) {
    static_assert(N > 0);
    std::array<ZnElement, N> result;
    result[0] = values[0];
    for (std::size_t i = 1; i < N; ++i) {
        result[i] = result[i - 1] * values[i];
    }
    // For a selected commitment, include x^m as the last factor of the product.
    // Recover x^(-m) and the inverse of the original product in the same pass.
    auto inverse = divisor ? (*divisor * result.back()).inv() : result.back().inv();
    if (divisor) {
        auto reciprocal = result.back() * inverse;
        inverse *= *divisor;
        *divisor = std::move(reciprocal);
    }
    for (std::size_t i = N - 1; i > 0; --i) {
        result[i] = result[i - 1] * inverse;
        inverse *= values[i];
    }
    result[0] = std::move(inverse);
    return result;
}

// The prover and verifier construct these public coefficients in the same order.
// No digit, multiplicity or blinding factor is needed to evaluate them.
struct Circuit {
    ScalarVector value_weights; // lambda^i * w_j for each digit block.
    ScalarVector input_weights; // 1, lambda, ..., lambda^(M-1) for the M input points.
    ScalarVector weights;       // mu, ..., mu^N.
    // p_n(T) = v + T*r + T^2*l + T^3*o.
    ScalarVector v;
    ScalarVector r;
    ScalarVector l;
    ScalarVector o;
    ScalarVector shape;         // Constant term of c(T).
    ZnElement affine;           // Coefficient of T^3 in p_s - ||p_n||^2.
};

Circuit circuit(const PublicParameters& pp, std::size_t inputs, const ScalarVector& weights,
                const Challenges& ch, std::span<const ZnElement> inverse,
                const ZnElement& mu_inverse, const ZnElement& delta_inverse) {
    const auto count = inputs * std::max<std::size_t>(1, weights.size());
    const auto& ring = *pp.ring_ctx;
    const auto one = ring.get_one();
    const auto zero = ring.get_zero();
    const auto length = norm_length(pp.range_bits, count);
    const auto digits = pp.range_bits / kDigitBits;
    const auto used = count * digits;
    const ZnElement base(ring, BigInt(kBase));
    const auto mu = ch.rho * ch.rho;

    Circuit result;
    // For V_i = g*r_i + h*sum_j w_j*v_ij, digit t of v_ij has coefficient lambda^i * w_j * 16^t.
    // The M commitments fix the shape exponents.
    result.value_weights.reserve(count);
    result.input_weights.reserve(inputs);
    auto lambda_m = one;
    for (std::size_t i = 0; i < inputs; ++i) {
        result.input_weights.push_back(lambda_m);
        if (weights.empty()) {
            result.value_weights.push_back(lambda_m);
        } else if (i == 0) {
            // The first row has coefficient lambda^0 = 1.
            result.value_weights.insert(result.value_weights.end(), weights.begin(), weights.end());
        } else {
            for (const auto& w : weights) {
                result.value_weights.push_back(lambda_m * w);
            }
        }
        lambda_m *= ch.lambda;
    }

    // Eq. (23). The value rows occupy powers 0 through M-1 of lambda.
    // The membership row at lambda^M uses
    //   sum_i r_i = N_d/alpha - sum_{j=1}^15 m_j * (1/alpha - 1/(alpha+j)).
    result.weights.resize(length);
    result.v.resize(length);
    result.r.assign(length, zero);
    result.l.assign(length, zero);
    result.o.assign(length, zero);
    auto affine = ZnElement(ring, BigInt(used)) * lambda_m * inverse[0];
    auto weight = one;
    auto inverse_weight = one;
    auto shape = ch.lambda * lambda_m;
    auto place = one;
    const auto o_factor = lambda_m * delta_inverse;

    // Divide by mu^(k+1) where the weighted inner product will supply this factor again.
    // The shape constraints also cover the unused norm coordinates.
    for (std::size_t k = 0; k < length; ++k) {
        weight *= mu;
        inverse_weight *= mu_inverse;
        result.weights[k] = weight;
        result.v[k] = shape * inverse_weight;
        shape *= lambda_m;

        // Only occupied digit positions contribute to the reconstructed values.
        if (k < used) {
            if (k % digits == 0) {
                place = result.value_weights[k / digits];
            }
            result.l[k] = place * inverse_weight;
            result.r[k] = lambda_m * inverse_weight + ch.alpha;
            affine += weight;
            place *= base;
        }

        // Position k of n_O counts occurrences of k + 1,
        // independently of the digit at position k of n_L.
        if (k < kBase - 1) {
            result.o[k] = o_factor * (inverse[0] - inverse[k + 1]) * inverse_weight;
        }
    }

    // The shape rows constrain each input to the plane spanned by G and H_0.
    // Leave H_0 free for the blinding factor of the input.
    result.shape.push_back(zero);
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        result.shape.push_back(shape);
        shape *= lambda_m;
    }
    // Eq. (24) and Section 7. Both affine terms carry the factor two.
    result.affine = affine + affine;
    return result;
}

// The masking scalars are private.
// Propagate a failure of the random source even when assertions are disabled.
ZnElement random_scalar(const Zn& ring) {
    ZnElement x(&ring);
    TAIHANG_CHECK(BN_priv_rand_range(x.value.bn_ptr, ring.modulus.bn_ptr) == 1,
                  "Bulletproofs++ scalar generation failed");
    return x;
}

// Eq. (22) fixes the zero coordinates of each blinding vector. 
// In particular r_O[4], r_L[3] and r_R[2] do not contribute to the coefficient of T^3.
struct BlindingPattern {
    std::size_t gap;
    std::size_t last;

    bool active(std::size_t i) const { return i != gap && i <= last; }
};

constexpr BlindingPattern kLeft{3, 5};
constexpr BlindingPattern kOutput{4, 6};
constexpr BlindingPattern kRight{2, 4};
constexpr BlindingPattern kMask{kLinearLength, kLinearLength - 1};

Blinding blinding(const Zn& ring, BlindingPattern pattern) {
    Blinding result;
    for (std::size_t i = 0; i < result.size(); ++i) {
        result[i] = pattern.active(i) ? random_scalar(ring) : ring.get_zero();
    }
    return result;
}

ECPoint commit(const PublicParameters& pp, const Opening& opening, std::size_t used,
               BlindingPattern pattern, const ZnElement* linear = nullptr) {
    // Omit only the slots fixed to zero by Eq. (22). 
    // Keep the same single-scalar multiplications for all witnesses of a given size.
    const auto& bases = pp.norm;
    auto point = pp.h * opening.r[0];
    for (std::size_t i = 1; i < kLinearLength; ++i) {
        if (pattern.active(i)) {
            point.add_inplace(bases.vector_h[i - 1] * opening.r[i]);
        }
    }
    if (linear) {
        point.add_inplace(bases.vector_h.back() * *linear);
    }

    constexpr std::size_t kBlockSize = 32;
    const auto blocks = (used + kBlockSize - 1) / kBlockSize;
    std::vector<ECPoint> sums(blocks, pp.group_ctx->get_infinity());
    #pragma omp parallel for if(blocks > 1) num_threads(config::thread_num)
    for (std::size_t block = 0; block < blocks; ++block) {
        const auto end = std::min(used, kBlockSize * (block + 1));
        for (std::size_t i = kBlockSize * block; i < end; ++i) {
            sums[block].add_inplace(bases.vector_g[i] * opening.n[i]);
        }
    }
    for (const auto& sum : sums) {
        point.add_inplace(sum);
    }
    return point;
}

// Both operands are base-16 digits.
// The high bit of the unsigned difference is set precisely when the exclusive-or is zero.
unsigned equal_digit(unsigned x, unsigned y) {
    return ((x ^ y) - 1u) >> (std::numeric_limits<unsigned>::digits - 1);
}

std::vector<unsigned> decompose(const PublicParameters& pp, const ScalarVector& values,
                                Opening& left, Opening& output) {
    const auto digits = pp.range_bits / kDigitBits;
    std::vector<unsigned> d;
    d.reserve(values.size() * digits);

    // Accumulate one histogram across all values.
    // Each consecutive block of range_bits/4 entries in n_L represents one value.
    std::array<std::size_t, kBase> counts{};
    for (const auto& value : values) {
        const auto bytes = value.to_bytes();
        for (std::size_t j = 0; j < digits; ++j) {
            // Taihang encodes scalars in big-endian order.
            // Start with the low nibble of the last byte to obtain the coefficient of 16^j.
            const auto byte = bytes[bytes.size() - 1 - j / 2];
            const auto digit = static_cast<unsigned>(byte >> (kDigitBits * (j % 2))) & 0x0fu;
            left.n[d.size()] = ZnElement(pp.ring_ctx, BigInt(digit));
            d.push_back(digit);
            for (unsigned k = 1; k < kBase; ++k) {
                counts[k] += equal_digit(k, digit);
            }
        }
    }

    // Store only m_1,...,m_15. 
    // The public number of digits minus their sum gives m_0,
    // including leading zero digits.
    for (std::size_t j = 1; j < kBase; ++j) {
        output.n[j - 1] = ZnElement(pp.ring_ctx, BigInt(counts[j]));
    }
    return d;
}

void fill_reciprocals(const std::vector<unsigned>& digits,
                      const std::array<ZnElement, kBase>& inverse,
                      Opening& right) {
    // Scan all sixteen entries in the same order for each digit.
    std::array<std::vector<std::uint8_t>, kBase> table;
    for (std::size_t j = 0; j < kBase; ++j) {
        table[j] = inverse[j].to_bytes();
    }
    std::vector<std::uint8_t> bytes(table.front().size());
    for (std::size_t i = 0; i < digits.size(); ++i) {
        std::fill(bytes.begin(), bytes.end(), 0);
        for (unsigned j = 0; j < kBase; ++j) {
            const unsigned mask = 0u - equal_digit(digits[i], j);
            for (std::size_t k = 0; k < bytes.size(); ++k) {
                bytes[k] |= static_cast<std::uint8_t>(mask & table[j][k]);
            }
        }
        right.n[i].from_bytes(bytes.data(), bytes.size());
    }
}

ZnElement aggregate(const ScalarVector& weights, const ScalarVector& input) {
    auto sum = weights.front().ring_ctx->get_zero();
    for (std::size_t i = 0; i < input.size(); ++i) {
        sum += weights[i] * input[i];
    }
    // The input commitments enter C(tau) with coefficient 2*tau^3.
    return sum + sum;
}

/**
 * @brief Solve the eight error coefficients in Eq. (31).
 *
 * Store the coefficient of T^j at index j+2.
 * The four rows of w(T) have degrees -1,0,1,2.
 * Subtracting ||w + p_n||^2 from ||p_n||^2 leaves -<w,w + 2*p_n>_mu,
 * so the public square need not be expanded.
 */
Blinding solve_blinding(const Circuit& circuit, const Challenges& ch,
                        const Opening& left, const Opening& output, const Opening& right,
                        const ScalarVector& mask, const ZnElement& linear_mask,
                        const ZnElement& value, const ZnElement& randomness,
                        const ZnElement& beta_inverse) {
    const auto& ring = *value.ring_ctx;
    const auto zero = ring.get_zero();
    std::array<ZnElement, 9> residual;
    residual.fill(zero);
    residual[5] = value + circuit.affine;

    // In the norm coordinates the four witness terms are
    //   w(T) = T^(-1)*n_S + delta*n_O + T*n_L + T^2*n_R.
    // The term of degree three is fixed by the range and membership rows.
    const auto length = mask.size();
    for (std::size_t k = 0; k < length; ++k) {
        const std::array<ZnElement, 4> w = {mask[k], ch.delta * output.n[k],
                                           left.n[k], right.n[k]};
        const std::array<ZnElement, 4> p = {circuit.v[k], circuit.r[k],
                                           circuit.l[k], circuit.o[k]};
        // Group equal degrees of w^2 before computing the mixed terms.
        for (std::size_t i = 0; i < w.size(); ++i) {
            const auto weighted = circuit.weights[k] * w[i];
            const auto twice = weighted + weighted;
            residual[2 * i] -= weighted * w[i];
            for (std::size_t j = 0; j < i; ++j) {
                residual[i + j] -= twice * w[j];
            }
            for (std::size_t j = 0; j < p.size(); ++j) {
                residual[i + j + 1] -= twice * p[j];
            }
        }
    }

    // Add the committed part of r_0(T) and subtract <c(T), l_hat(T)>.
    // Only slot 1 receives the blinding of the aggregated input.
    residual[2] += ch.delta * output.r[0];
    residual[3] += left.r[0];
    residual[4] += right.r[0];
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        const std::array<ZnElement, 4> r = {ch.delta * output.r[j], left.r[j],
                                            right.r[j], j == 1 ? randomness : zero};
        const auto offset = static_cast<std::size_t>(kExponents[j - 1] + 2);
        for (std::size_t i = 0; i < r.size(); ++i) {
            residual[i + 2] -= circuit.shape[j - 1] * r[i];
            // The fixed zero pattern eliminates every power above six.
            if (i + offset < residual.size()) {
                residual[i + offset] -= ch.beta * r[i];
            }
        }
    }

    // T^3 is the value row.
    // No coordinate of C_S can change it.
    // Each other coefficient except T^-1 determines one slot.
    if (!residual[5].value.is_zero()) {
        throw std::logic_error("Bulletproofs++ value row does not vanish");
    }

    // Index d + 2 represents the coefficient of T^d.
    // Multiplication by T^(-1)
    // shifts the exponent of each nonconstant entry of c(T) down by one.
    Blinding r_s;
    r_s[0] = circuit.shape.back() * linear_mask - residual[1];
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        const auto index = static_cast<std::size_t>(kExponents[j - 1] + 1);
        r_s[j] = residual[index] * beta_inverse;
        // Slot zero has divisor -1, as corrected in Section 7.
        r_s[0] += circuit.shape[j - 1] * r_s[j];
    }
    return r_s;
}

/** Evaluate p_n(tau) and c(tau) of Eq. (24) on both sides. */
struct Evaluation {
    ZnElement tau;
    ZnElement inverse;
    ZnElement square;
    ZnElement cube;
    ScalarVector p_n;
    ScalarVector c;
};

ZnElement evaluation_challenge(Transcript& transcript, const ECPoint& c_s) {
    transcript.stream << c_s;
    return transcript.challenge("tau");
}

// Both parties evaluate the public polynomials at the same point
// before starting the norm argument.
Evaluation evaluate(const Circuit& circuit, const Challenges& ch,
                    const ZnElement& tau, const ZnElement& tau_inverse) {
    const auto square = tau * tau;
    Evaluation result{tau, tau_inverse, square, square * tau, circuit.v, circuit.shape};
    for (std::size_t i = 0; i < result.p_n.size(); ++i) {
        result.p_n[i] += tau * (circuit.r[i] + tau * (circuit.l[i] + tau * circuit.o[i]));
    }
    result.c[0] += ch.beta * result.inverse;
    // Skip T^4 so that the T^-1 masks cannot affect the value row.
    auto power = ch.beta;
    int degree = 0;
    for (std::size_t j = 1; j < kExponents.size(); ++j) {
        while (degree < kExponents[j]) {
            power *= tau;
            ++degree;
        }
        result.c[j] += power;
    }
    return result;
}

norm_linear::Witness opening_at(const Evaluation& e, const Challenges& ch,
                                const Opening& left, const Opening& output,
                                const Opening& right, const Opening& mask,
                                const ZnElement& linear_mask, const ZnElement& randomness) {
    // Eq. (26). H_0 is the blinding base of every input V_i.
    norm_linear::Witness witness{ScalarVector(kLinearLength), e.p_n};
    for (std::size_t k = 0; k < witness.n.size(); ++k) {
        witness.n[k] += e.inverse * mask.n[k] + ch.delta * output.n[k] +
                        e.tau * left.n[k] + e.square * right.n[k];
    }

    // The scalar r[0] multiplies u. 
    // Slots r[1],...,r[7] multiply H_0,...,H_6,
    // leaving H_7 for the independent linear mask in C_S.
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        witness.l[j - 1] = e.inverse * mask.r[j] + ch.delta * output.r[j] +
                           e.tau * left.r[j] + e.square * right.r[j];
    }
    witness.l.front() += e.cube * randomness;
    witness.l.back() = e.inverse * linear_mask;
    return witness;
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t range_bits,
                       std::size_t max_aggregation) {
    if (curve_id != NID_X9_62_prime256v1) {
        throw std::invalid_argument("Bulletproofs++ requires P-256");
    }
    const auto group = std::make_shared<ECGroup>(curve_id);
    const auto ring = std::make_shared<Zn>(group->order);
    // Use the same Pedersen bases as Bulletproofs.
    // The norm generators have their own domain, distinct from the inner-product generators.
    const auto h = hash_to_curve_standard(
        "taihang/bulletproof/base-h", "TAIHANG-PROTOCOLS-V01-P256_XMD:SHA-256_SSWU_RO_", *group);
    return setup(group, ring, group->get_generator(), h, range_bits, max_aggregation);
}

PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       const ECPoint& g,
                       const ECPoint& h,
                       std::size_t range_bits,
                       std::size_t max_aggregation) {
    const auto length = norm_length(range_bits, max_aggregation);
    if (!length) {
        throw std::invalid_argument("invalid Bulletproofs++ dimensions");
    }
    auto norm = norm_linear::detail::setup(group_ctx, ring_ctx, h, g, length, kLinearLength);
    return {group_ctx->curve_id, range_bits, max_aggregation, group_ctx, ring_ctx,
            g, h, std::move(norm)};
}

// Use the actual number of values 
// to recover the number of folding rounds and the lengths of the two final vectors.
Proof initialize_proof(const PublicParameters& pp,
                       std::size_t aggregation) {
    if (!valid_parameters(pp, aggregation)) {
        throw std::invalid_argument("invalid Bulletproofs++ aggregation");
    }
    const auto length = norm_length(pp.range_bits, aggregation);
    return {ECPoint(pp.group_ctx), ECPoint(pp.group_ctx), ECPoint(pp.group_ctx),
            ECPoint(pp.group_ctx), norm_linear::detail::initialize_proof(pp.norm, length)};
}

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    const auto* group = proof.c_l.group_ctx;
    for (const auto* point : {&proof.c_l, &proof.c_o, &proof.c_r, &proof.c_s}) {
        if (!group || point->group_ctx != group || !point->pt_ptr) {
            os.setstate(std::ios::failbit);
            return os;
        }
    }
    return os << proof.c_l << proof.c_o << proof.c_r << proof.c_s << proof.norm;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    using norm_linear::detail::read_point;
    const auto* group = proof.c_l.group_ctx;
    if (!group || proof.c_o.group_ctx != group || proof.c_r.group_ctx != group ||
        proof.c_s.group_ctx != group) {
        is.setstate(std::ios::failbit);
        return is;
    }

    // Publish the four commitments only after the complete opening has been read.
    ECPoint c_l(group), c_o(group), c_r(group), c_s(group);
    if (read_point(is, c_l) && read_point(is, c_o) && read_point(is, c_r) &&
        read_point(is, c_s) && (is >> proof.norm)) {
        proof.c_l = std::move(c_l);
        proof.c_o = std::move(c_o);
        proof.c_r = std::move(c_r);
        proof.c_s = std::move(c_s);
    }
    return is;
}

detail::ProverState::ProverState(Opening&& l, Opening&& o, std::vector<unsigned>&& d)
    : left(std::move(l)), output(std::move(o)), digits(std::move(d)) {}

// In a composed proof the caller may need C_L and C_O to derive the column weights.
// Retain their openings for respond().
detail::ProverState detail::prepare(const PublicParameters& pp,
                                   const ScalarVector& values,
                                   Proof& proof) {
    if (!valid_bases(pp, values.size())) {
        throw std::invalid_argument("invalid Bulletproofs++ dimensions");
    }
    for (const auto& v : values) {
        if (!canonical(v, pp) || v.value.get_bit_length() > pp.range_bits) {
            throw std::invalid_argument("Bulletproofs++ value outside the range");
        }
    }

    // Fix the digits and multiplicities before the reciprocal challenge.
    const auto& ring = *pp.ring_ctx;
    const auto length = norm_length(pp.range_bits, values.size());
    Opening left{ScalarVector(length, ring.get_zero()), blinding(ring, kLeft)};
    Opening output{ScalarVector(length, ring.get_zero()), blinding(ring, kOutput)};
    auto digits = decompose(pp, values, left, output);
    proof.c_l = commit(pp, left, digits.size(), kLeft);
    proof.c_o = commit(pp, output, kBase - 1, kOutput);
    return {std::move(left), std::move(output), std::move(digits)};
}

namespace {

// The row commitments are fixed by the transcript. 
// Only their openings enter the calculation of C_R, C_S and the norm witness.
void respond_circuit(const PublicParameters& pp, std::size_t inputs,
                     const Witness& witness, const ScalarVector& weights,
                     detail::ProverState&& state, Proof& proof,
                     std::ostringstream& transcript, const FirstRound* first,
                     ZnElement* divisor = nullptr) {
    if (!inputs || (first && !first->matches(pp, proof)) ||
        (divisor && (!canonical(*divisor, pp) || divisor->value.is_zero())) ||
        witness.randomness.size() != inputs ||
        witness.values.size() != inputs * std::max<std::size_t>(1, weights.size()) ||
        state.digits.size() != witness.values.size() * (pp.range_bits / kDigitBits) ||
        state.left.n.size() != norm_length(pp.range_bits, witness.values.size()) ||
        state.output.n.size() != state.left.n.size() ||
        !valid_opening(pp, state.left) || !valid_opening(pp, state.output) ||
        !std::all_of(state.digits.begin(), state.digits.end(),
                     [](unsigned digit) { return digit < kBase; }) ||
        (!first && (!valid_point(proof.c_l, pp.group_ctx.get()) ||
                    !valid_point(proof.c_o, pp.group_ctx.get()))) ||
        !std::all_of(witness.values.begin(), witness.values.end(), [&](const ZnElement& v) {
            return canonical(v, pp) && v.value.get_bit_length() <= pp.range_bits;
        }) ||
        !std::all_of(witness.randomness.begin(), witness.randomness.end(),
                     [&](const ZnElement& r) { return canonical(r, pp); })) {
        throw std::invalid_argument("invalid Bulletproofs++ statement or witness");
    }
    const auto& ring = *pp.ring_ctx;
    auto [left, output, digits] = std::move(state);
    const auto length = left.n.size();
    Transcript rounds(transcript, *pp.ring_ctx);
    const auto alpha = reciprocal_challenge(rounds, proof, first);
    const auto inverse = batch_invert(digit_denominators(alpha), divisor);

    // Each occupied pair satisfies n_L[i]*n_R[i] = 1 - alpha*n_R[i].
    Opening right{ScalarVector(length, ring.get_zero()), blinding(ring, kRight)};
    fill_reciprocals(digits, inverse, right);
    proof.c_r = commit(pp, right, digits.size(), kRight);

    const auto ch = circuit_challenges(rounds, proof, alpha);

    // The prover needs the digit reciprocals before C_R. 
    // The remaining denominators of the circuit and the mask are now available together.
    const auto [mu_inverse, delta_inverse, beta_inverse] =
        batch_invert(std::array{ch.rho * ch.rho, ch.delta, ch.beta});
    const auto rows = circuit(pp, inputs, weights, ch, inverse, mu_inverse, delta_inverse);

    // Weight each value by lambda^i*w_j, but each input blinding factor only by lambda^i,
    // since the entire row shares one commitment.
    const auto value = aggregate(rows.value_weights, witness.values);
    auto randomness = aggregate(rows.input_weights, witness.randomness);
    if (divisor) {
        // Both value rows have the same denominator x^m. 
        // Its reciprocal was obtained with the digit reciprocals before C_R.
        randomness *= *divisor;
    }

    // The masks cover the full padded length, including unused digit slots.
    Opening mask{ScalarVector(length), {}};
    for (auto& x : mask.n) {
        x = random_scalar(ring);
    }
    const auto linear_mask = random_scalar(ring);
    mask.r = solve_blinding(rows, ch, left, output, right, mask.n, linear_mask,
                            value, randomness, beta_inverse);
    proof.c_s = commit(pp, mask, length, kMask, &linear_mask);

    // Only the opening of C(tau) is needed by the prover.
    const auto tau = evaluation_challenge(rounds, proof.c_s);
    const auto e = evaluate(rows, ch, tau, tau.inv());
    auto opening = opening_at(e, ch, left, output, right, mask, linear_mask, randomness);
    proof.norm = norm_linear::detail::prove_embedded(pp.norm, e.c, ch.rho,
                                                    std::move(opening), transcript.view());
}

bool verify_circuit(const PublicParameters& pp, std::size_t count,
                    const ScalarVector& weights, const Proof& proof,
                    std::ostringstream& transcript, const FirstRound* first,
                    const auto& append_inputs, ZnElement* divisor = nullptr) {
    // In the selection protocol C_L and C_O have already entered the transcript.
    const auto* group = pp.group_ctx.get();
    if ((!first && (!valid_point(proof.c_l, group) || !valid_point(proof.c_o, group))) ||
        !valid_point(proof.c_r, group) || !valid_point(proof.c_s, group)) {
        return false;
    }
    Transcript rounds(transcript, *pp.ring_ctx);
    const auto alpha = reciprocal_challenge(rounds, proof, first);
    const auto ch = circuit_challenges(rounds, proof, alpha);
    const auto tau = evaluation_challenge(rounds, proof.c_s);

    // The verifier has C_R and C_S. 
    // Invert alpha + j, mu, delta and tau together after deriving the challenges in transcript order.
    auto denominators = digit_denominators<kBase + 3>(alpha);
    denominators[kBase] = ch.rho * ch.rho;
    denominators[kBase + 1] = ch.delta;
    denominators[kBase + 2] = tau;
    const auto inverse = batch_invert(denominators, divisor);
    const auto rows = circuit(pp, count, weights, ch, inverse, inverse[kBase], inverse[kBase + 1]);
    const auto e = evaluate(rows, ch, tau, inverse[kBase + 2]);

    // The coefficient of the value generator in P(tau)
    // is the weighted norm of p_n(tau) plus the affine term of degree three.
    auto p_s = rows.affine * e.cube;
    for (std::size_t k = 0; k < e.p_n.size(); ++k) {
        p_s += rows.weights[k] * e.p_n[k] * e.p_n[k];
    }

    // Eq. (25). C(tau) = P(tau) + C_S/tau + delta*C_O + tau*C_L
    //                   + tau^2*C_R + 2*tau^3*sum_i lambda^i V_i.
    std::vector<const ECPoint*> points{&proof.c_s, &proof.c_o, &proof.c_l, &proof.c_r};
    ScalarVector scalars{e.inverse, ch.delta, e.tau, e.square};
    if (!append_inputs(points, scalars, p_s, e.cube + e.cube, rows.input_weights)) {
        return false;
    }

    // The statement or selection verifier checked the input points,
    // and each circuit commitment was checked before its challenge. 
    // Include the terms of C(tau) in the MSM for the folded opening.
    return norm_linear::detail::verify_with_checked_points(
        pp.norm, e.c, ch.rho, p_s, e.p_n, std::move(points), std::move(scalars),
        proof.norm, transcript.view());
}

// Each explicit commitment contributes one term of Eq. (25).
bool verify_commitments(const PublicParameters& pp, const Statement& statement,
                        const ScalarVector& weights, const Proof& proof,
                        std::ostringstream& transcript, const FirstRound* first = nullptr) {
    const auto& v = statement.commitments;
    const auto append = [&](auto& points, auto& scalars, ZnElement&,
                            const ZnElement& factor, const ScalarVector& powers) {
        for (std::size_t i = 0; i < v.size(); ++i) {
            points.push_back(&v[i]);
            scalars.push_back(factor * powers[i]);
        }
        return true;
    };
    return verify_circuit(pp, v.size(), weights, proof, transcript, first, append);
}

} // namespace

void detail::respond(const PublicParameters& pp,
                     const Statement& statement,
                     const Witness& witness,
                     const ScalarVector& weights,
                     ProverState&& state,
                     Proof& proof,
                     std::ostringstream& transcript,
                     const FirstRound* first) {
    if (!valid_statement(pp, statement, weights)) {
        throw std::invalid_argument("invalid Bulletproofs++ statement");
    }
    respond_circuit(pp, statement.commitments.size(), witness, weights, std::move(state),
                    proof, transcript, first);
}

void detail::respond_selected(const PublicParameters& pp,
                              const Witness& witness,
                              const ScalarVector& weights,
                              ProverState&& state,
                              Proof& proof,
                              std::ostringstream& transcript,
                              const FirstRound& first,
                              const ZnElement* divisor) {
    auto denominator = divisor ? *divisor : ZnElement();
    respond_circuit(pp, selected_rows(pp, weights), witness, weights, std::move(state),
                    proof, transcript, &first, divisor ? &denominator : nullptr);
}

bool detail::verify_embedded(const PublicParameters& pp,
                             const Statement& statement,
                             const ScalarVector& weights,
                             const Proof& proof,
                             std::ostringstream& transcript,
                             const FirstRound* first) {
    return (!first || first->matches(pp, proof)) &&
           valid_statement(pp, statement, weights) &&
           verify_commitments(pp, statement, weights, proof, transcript, first);
}

bool detail::verify_selected(const PublicParameters& pp,
                             const Selection& selection,
                             const ScalarVector& weights,
                             const Proof& proof,
                             std::ostringstream& transcript,
                             const FirstRound& first) {
    const auto count = selected_rows(pp, weights);
    if (!count || !first.matches(pp, proof) || !selection.append ||
        !canonical(selection.divisor, pp) || selection.divisor.value.is_zero()) {
        return false;
    }

    auto divisor = selection.divisor;
    // Eq. (25) contributes 2*tau^3*V. For a positive interval the two rows give
    //
    //   V + lambda*(V - h*sum_j w_j) = (1 + lambda)*V - h*lambda*sum_j w_j.
    //
    // Since h = u, subtract the shift from p_s and include each base of V once.
    const auto append = [&](auto& points, auto& scalars, ZnElement& p_s,
                            ZnElement factor, const ScalarVector& powers) {
        if (count == 2) {
            auto sum = pp.ring_ctx->get_zero();
            for (const auto& weight : weights) {
                sum += weight;
            }
            const auto shifted = factor * powers[1];
            p_s -= shifted * sum;
            factor += shifted;
        }
        // The batch inversion has replaced x^m by x^(-m). 
        // Apply it only to the coefficient of G. 
        // The shift on h is already normalized.
        factor *= divisor;
        const auto size = points.size();
        return selection.append(factor, points, scalars) && points.size() > size &&
               points.size() == scalars.size();
    };
    return verify_circuit(pp, count, weights, proof, transcript, &first, append, &divisor);
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    if (statement.commitments.size() != witness.values.size() ||
        witness.randomness.size() != witness.values.size() ||
        !valid_statement(pp, statement, {})) {
        throw std::invalid_argument("invalid Bulletproofs++ statement or witness");
    }

    // For the ordinary range statement, V_i = g*r_i + h*v_i.
    // The empty weight vector selects one value per commitment.
    Proof proof;
    auto state = detail::prepare(pp, witness.values, proof);
    auto transcript = transcript_for(pp, statement, context);
    detail::respond(pp, statement, witness, {}, std::move(state), proof, transcript);
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    if (!valid_statement(pp, statement, {})) {
        return false;
    }
    auto transcript = transcript_for(pp, statement, context);
    return verify_commitments(pp, statement, {}, proof, transcript);
}

} // namespace taihang::zkp::range_proofs::bulletproof_plus_plus
