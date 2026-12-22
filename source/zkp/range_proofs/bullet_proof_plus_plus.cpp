/****************************************************************************
 * @file      bullet_proof_plus_plus.cpp
 * @brief     Aggregated Bulletproofs++ range argument.
 *
 * Equation numbers refer to Section 5 of Notes on BulletProofs++ Range
 * Proofs (ePrint 2026/2648). The single-value argument uses the same
 * circuit with M = 1.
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
#include <sstream>
#include <stdexcept>
#include <utility>

namespace taihang::zkp::range_proofs::bulletproof_plus_plus {
namespace {

using ScalarVector = std::vector<ZnElement>;
using Blinding = std::array<ZnElement, 8>;
using norm_linear::detail::challenge;

constexpr std::size_t kBase = 16;
constexpr std::size_t kLinearLength = 8;
// Exponents of T in the seven nonconstant entries of c(T), Eq. (24).
constexpr std::array<int, 7> kExponents = {-1, 1, 2, 3, 5, 6, 7};

std::size_t norm_length(std::size_t bits, std::size_t count) {
    // Eq. (20). The first fifteen coordinates of n_O hold m_1,...,m_15.
    // Leave space for the linear generators and the final MSM.
    if (bits < 4 || bits > 64 || bits % 4 != 0 || !count ||
        count > (ScalarVector().max_size() / 4) / (bits / 4)) {
        return 0;
    }
    return std::bit_ceil(std::max(kBase, count * (bits / 4)));
}

bool valid_point(const ECPoint& p, const ECGroup* group) {
    return p.group_ctx == group && p.pt_ptr && p.is_on_curve();
}

bool valid_parameters(const PublicParameters& pp, std::size_t count) {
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
           !pp.g.is_at_infinity() && !pp.h.is_at_infinity() &&
           pp.g == pp.norm.vector_h[0] && pp.h == pp.norm.u;
}

bool valid_statement(const PublicParameters& pp, const Statement& statement) {
    const auto& v = statement.commitments;
    if (!valid_parameters(pp, v.size())) return false;
    const auto length = norm_length(pp.range_bits, v.size());
    const auto base = [&](const ECPoint& point) {
        return valid_point(point, pp.group_ctx.get()) && !point.is_at_infinity();
    };
    const auto& norm = pp.norm;
    return std::all_of(norm.vector_g.data(), norm.vector_g.data() + length, base) &&
           std::all_of(norm.vector_h.begin() + 1, norm.vector_h.end(), base) &&
           std::all_of(v.begin(), v.end(), [&](const ECPoint& point) {
               return valid_point(point, pp.group_ctx.get());
           });
}

bool valid_witness(const PublicParameters& pp, const Witness& witness, std::size_t count) {
    const auto canonical = [&](const ZnElement& x) {
        return x.ring_ctx == pp.ring_ctx.get() && x.value.bn_ptr &&
               x.value.is_non_negative() && x.value < pp.ring_ctx->modulus;
    };
    return witness.values.size() == count && witness.randomness.size() == count &&
           std::all_of(witness.values.begin(), witness.values.end(), [&](const ZnElement& x) {
               return canonical(x) && x.value.get_bit_length() <= pp.range_bits;
           }) &&
           std::all_of(witness.randomness.begin(), witness.randomness.end(), canonical);
}

std::ostringstream transcript_for(const PublicParameters& pp, const Statement& statement,
                                  std::string_view context) {
    // The version fixes the derived bases. Bind both caller-supplied bases
    // and the actual number of commitments, independently of capacity.
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << "taihang/bulletproof-plus-plus/v1/P-256/" << pp.range_bits << '/'
               << statement.commitments.size() << '/' << context.size() << '/'
               << context << pp.g << pp.h;
    for (const auto& point : statement.commitments) transcript << point;
    return transcript;
}

struct Challenges {
    ZnElement alpha;
    ZnElement rho;
    ZnElement lambda;
    ZnElement beta;
    ZnElement delta;
};

ZnElement reciprocal_challenge(std::ostringstream& transcript, const PublicParameters& pp,
                               const Proof& proof) {
    transcript << proof.c_l << proof.c_o;
    return challenge(transcript, *pp.ring_ctx, "alpha", kBase - 1);
}

Challenges circuit_challenges(std::ostringstream& transcript, const PublicParameters& pp,
                               const Proof& proof, const ZnElement& alpha) {
    transcript << proof.c_r;
    const auto& ring = *pp.ring_ctx;
    return {alpha, challenge(transcript, ring, "rho"), challenge(transcript, ring, "lambda"),
            challenge(transcript, ring, "beta"), challenge(transcript, ring, "delta")};
}

// Invert all alpha + j with one field inversion. The challenge excludes
// the sixteen poles, independently of the prover's actual digits.
ScalarVector reciprocals(const ZnElement& alpha) {
    const auto one = alpha.ring_ctx->get_one();
    ScalarVector result(kBase, one);
    auto x = alpha;
    auto product = one;
    for (auto& prefix : result) {
        prefix = product;
        product *= x;
        x += one;
    }
    auto inverse = product.inv();
    for (std::size_t i = kBase; i-- > 0;) {
        x -= one;
        result[i] *= inverse;
        inverse *= x;
    }
    return result;
}

struct Circuit {
    ScalarVector value_weights; ///< 1, lambda, ..., lambda^(M-1).
    ScalarVector weights;       ///< mu, ..., mu^N.
    ScalarVector v, r, l, o;    ///< Coefficients of p_n in increasing degree.
    ScalarVector shape;         ///< Constant term of c(T).
    ZnElement affine;           ///< Coefficient of T^3 in p_s - ||p_n||^2.
};

Circuit circuit(const PublicParameters& pp, std::size_t count, const Challenges& ch,
                const ScalarVector& inverse) {
    const auto& ring = *pp.ring_ctx;
    const auto one = ring.get_one();
    const auto zero = ring.get_zero();
    const auto length = norm_length(pp.range_bits, count);
    const auto digits = pp.range_bits / 4;
    const auto used = count * digits;
    const ZnElement base(ring, BigInt(kBase));
    const auto mu = ch.rho * ch.rho;
    const auto mu_inverse = mu.inv();

    Circuit result;
    result.value_weights.reserve(count);
    auto lambda_m = one;
    for (std::size_t i = 0; i < count; ++i) {
        result.value_weights.push_back(lambda_m);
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
    const auto o_factor = lambda_m * ch.delta.inv();

    for (std::size_t k = 0; k < length; ++k) {
        weight *= mu;
        inverse_weight *= mu_inverse;
        result.weights[k] = weight;
        result.v[k] = shape * inverse_weight;
        shape *= lambda_m;
        if (k < used) {
            if (k % digits == 0) place = result.value_weights[k / digits];
            result.l[k] = place * inverse_weight;
            result.r[k] = lambda_m * inverse_weight + ch.alpha;
            affine += weight;
            place *= base;
        }
        if (k < kBase - 1) {
            result.o[k] = o_factor * (inverse[0] - inverse[k + 1]) * inverse_weight;
        }
    }

    // The shape rows constrain each input to the plane spanned by G
    // and H_0. Leave H_0 free for the blinding factor of the input.
    result.shape.push_back(zero);
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        result.shape.push_back(shape);
        shape *= lambda_m;
    }
    // Eq. (24) and Section 7. Both affine terms carry the factor two.
    result.affine = affine + affine;
    return result;
}

// The masking scalars are private. Propagate a failure of the random
// source even when assertions are disabled.
ZnElement random_scalar(const Zn& ring) {
    ZnElement x(&ring);
    TAIHANG_CHECK(BN_priv_rand_range(x.value.bn_ptr, ring.modulus.bn_ptr) == 1,
                  "Bulletproofs++ scalar generation failed");
    return x;
}

// The three commitments have the zero pattern of Eq. (22). In particular
// r_O[4], r_L[3] and r_R[2] do not contribute to the coefficient of T^3.
Blinding blinding(const Zn& ring, std::size_t gap, std::size_t last) {
    Blinding result;
    for (std::size_t i = 0; i < result.size(); ++i) {
        result[i] = (i == gap || i > last) ? ring.get_zero() : random_scalar(ring);
    }
    return result;
}

struct Opening {
    ScalarVector n;
    Blinding r;
};

ECPoint commit(const PublicParameters& pp, const Opening& opening, std::size_t used,
               const ZnElement* linear = nullptr) {
    // Use the single-scalar multiplication path for the witness. The
    // number of occupied slots depends only on the statement dimensions.
    const auto& bases = pp.norm;
    auto point = pp.h * opening.r[0];
    for (std::size_t i = 1; i < kLinearLength; ++i) {
        point.add_inplace(bases.vector_h[i - 1] * opening.r[i]);
    }
    if (linear) point.add_inplace(bases.vector_h.back() * *linear);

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
    for (const auto& sum : sums) point.add_inplace(sum);
    return point;
}

// Both operands are base-16 digits. The high bit of the unsigned
// difference is set precisely when the exclusive-or is zero.
unsigned equal_digit(unsigned x, unsigned y) {
    return ((x ^ y) - 1u) >> (std::numeric_limits<unsigned>::digits - 1);
}

std::vector<unsigned> decompose(const PublicParameters& pp, const Witness& witness,
                                Opening& left, Opening& output) {
    const auto digits = pp.range_bits / 4;
    std::vector<unsigned> d;
    d.reserve(witness.values.size() * digits);
    std::array<std::size_t, kBase> counts{};
    for (const auto& value : witness.values) {
        const auto bytes = value.to_bytes();
        for (std::size_t j = 0; j < digits; ++j) {
            const unsigned digit = (bytes[bytes.size() - 1 - j / 2] >> (4 * (j % 2))) & 15u;
            left.n[d.size()] = ZnElement(pp.ring_ctx, BigInt(digit));
            d.push_back(digit);
            for (unsigned k = 1; k < kBase; ++k) counts[k] += equal_digit(k, digit);
        }
    }
    for (std::size_t j = 1; j < kBase; ++j) {
        output.n[j - 1] = ZnElement(pp.ring_ctx, BigInt(counts[j]));
    }
    return d;
}

void fill_reciprocals(const std::vector<unsigned>& digits, const ScalarVector& inverse,
                      Opening& right) {
    // Scan all sixteen entries in the same order for each digit.
    std::array<std::vector<std::uint8_t>, kBase> table;
    for (std::size_t j = 0; j < kBase; ++j) table[j] = inverse[j].to_bytes();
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
    for (std::size_t i = 0; i < input.size(); ++i) sum += weights[i] * input[i];
    return sum + sum;
}

/**
 * @brief Solve the eight error coefficients in Eq. (31).
 *
 * Store the coefficient of T^j at index j+2. The four rows of w(T) have
 * degrees -1,0,1,2. Subtracting ||w + p_n||^2 from ||p_n||^2 leaves
 * -<w,w + 2*p_n>_mu, so the public square need not be expanded.
 */
Blinding solve_blinding(const Circuit& circuit, const Challenges& ch,
                        const Opening& left, const Opening& output, const Opening& right,
                        const ScalarVector& mask, const ZnElement& linear_mask,
                        const ZnElement& value, const ZnElement& randomness) {
    const auto& ring = *value.ring_ctx;
    const auto zero = ring.get_zero();
    std::array<ZnElement, 9> residual;
    residual.fill(zero);
    residual[5] = value + circuit.affine;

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
            for (std::size_t j = 0; j < i; ++j) residual[i + j] -= twice * w[j];
            for (std::size_t j = 0; j < p.size(); ++j) residual[i + j + 1] -= twice * p[j];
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
            if (i + offset < residual.size()) residual[i + offset] -= ch.beta * r[i];
        }
    }

    // T^3 is the value row. No coordinate of C_S can change it.
    // Each other coefficient except T^-1 determines one slot.
    if (!residual[5].value.is_zero()) {
        throw std::logic_error("Bulletproofs++ value row does not vanish");
    }
    Blinding r_s;
    const auto inverse = ch.beta.inv();
    r_s[0] = circuit.shape.back() * linear_mask - residual[1];
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        const auto index = static_cast<std::size_t>(kExponents[j - 1] + 1);
        r_s[j] = residual[index] * inverse;
        // Slot zero has divisor -1, as corrected in Section 7.
        r_s[0] += circuit.shape[j - 1] * r_s[j];
    }
    return r_s;
}

/** Evaluate p_n(tau) and c(tau) of Eq. (24) on both sides. */
struct Evaluation {
    ZnElement tau, inverse, square, cube;
    ScalarVector p_n, c;
};

Evaluation evaluate(const Circuit& circuit, const Challenges& ch,
                    std::ostringstream& transcript, const ECPoint& c_s) {
    transcript << c_s;
    const auto tau = challenge(transcript, *ch.rho.ring_ctx, "tau");
    const auto square = tau * tau;
    Evaluation result{tau, tau.inv(), square, square * tau, circuit.v, circuit.shape};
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
    for (std::size_t j = 1; j < kLinearLength; ++j) {
        witness.l[j - 1] = e.inverse * mask.r[j] + ch.delta * output.r[j] +
                           e.tau * left.r[j] + e.square * right.r[j];
    }
    witness.l.front() += e.cube * randomness;
    witness.l.back() = e.inverse * linear_mask;
    return witness;
}

} // namespace

PublicParameters setup(int curve_id, std::size_t range_bits, std::size_t max_aggregation) {
    if (curve_id != NID_X9_62_prime256v1) {
        throw std::invalid_argument("Bulletproofs++ requires P-256");
    }
    const auto group = std::make_shared<ECGroup>(curve_id);
    const auto ring = std::make_shared<Zn>(group->order);
    // Use the same Pedersen bases as Bulletproofs. The norm generators
    // have their own domain, distinct from the inner-product generators.
    const auto h = hash_to_curve_standard("taihang/bulletproof/base-h",
        "TAIHANG-PROTOCOLS-V01-P256_XMD:SHA-256_SSWU_RO_", *group);
    return setup(group, ring, group->get_generator(), h, range_bits, max_aggregation);
}

PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       const ECPoint& g, const ECPoint& h,
                       std::size_t range_bits, std::size_t max_aggregation) {
    const auto length = norm_length(range_bits, max_aggregation);
    if (!length) throw std::invalid_argument("invalid Bulletproofs++ dimensions");
    auto norm = norm_linear::detail::setup(group_ctx, ring_ctx, h, g, length, kLinearLength);
    return {group_ctx->curve_id, range_bits, max_aggregation, group_ctx, ring_ctx,
            g, h, std::move(norm)};
}

Proof initialize_proof(const PublicParameters& pp, std::size_t aggregation) {
    if (!valid_parameters(pp, aggregation)) {
        throw std::invalid_argument("invalid Bulletproofs++ aggregation");
    }
    const auto length = norm_length(pp.range_bits, aggregation);
    return {ECPoint(pp.group_ctx), ECPoint(pp.group_ctx), ECPoint(pp.group_ctx),
            ECPoint(pp.group_ctx), norm_linear::detail::initialize_proof(pp.norm, length)};
}

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    return os << proof.c_l << proof.c_o << proof.c_r << proof.c_s << proof.norm;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    using norm_linear::detail::read_point;
    for (auto point : {&proof.c_l, &proof.c_o, &proof.c_r, &proof.c_s}) {
        if (!read_point(is, *point)) return is;
    }
    return is >> proof.norm;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    const auto count = statement.commitments.size();
    if (!valid_statement(pp, statement) || !valid_witness(pp, witness, count)) {
        throw std::invalid_argument("invalid Bulletproofs++ statement or witness");
    }

    const auto& ring = *pp.ring_ctx;
    const auto length = norm_length(pp.range_bits, count);
    Proof proof{ECPoint(pp.group_ctx), ECPoint(pp.group_ctx),
                ECPoint(pp.group_ctx), ECPoint(pp.group_ctx), {}};
    auto transcript = transcript_for(pp, statement, context);

    // Fix the digits and multiplicities before the reciprocal challenge.
    Opening left{ScalarVector(length, ring.get_zero()), blinding(ring, 3, 5)};
    Opening output{ScalarVector(length, ring.get_zero()), blinding(ring, 4, 6)};
    const auto digits = decompose(pp, witness, left, output);
    proof.c_l = commit(pp, left, digits.size());
    proof.c_o = commit(pp, output, kBase - 1);
    const auto alpha = reciprocal_challenge(transcript, pp, proof);
    const auto inverse = reciprocals(alpha);

    // Each occupied pair satisfies n_L[i]*n_R[i] = 1 - alpha*n_R[i].
    Opening right{ScalarVector(length, ring.get_zero()), blinding(ring, 2, 4)};
    fill_reciprocals(digits, inverse, right);
    proof.c_r = commit(pp, right, digits.size());
    const auto ch = circuit_challenges(transcript, pp, proof, alpha);
    const auto rows = circuit(pp, count, ch, inverse);
    const auto value = aggregate(rows.value_weights, witness.values);
    const auto randomness = aggregate(rows.value_weights, witness.randomness);

    // The masks cover the full padded length, including unused digit slots.
    Opening mask{ScalarVector(length), {}};
    for (auto& x : mask.n) x = random_scalar(ring);
    const auto linear_mask = random_scalar(ring);
    mask.r = solve_blinding(rows, ch, left, output, right, mask.n, linear_mask, value, randomness);
    proof.c_s = commit(pp, mask, length, &linear_mask);

    // Only the opening of C(tau) is needed by the prover.
    const auto e = evaluate(rows, ch, transcript, proof.c_s);
    auto opening = opening_at(e, ch, left, output, right, mask, linear_mask, randomness);
    proof.norm = norm_linear::detail::prove_embedded(pp.norm, e.c, ch.rho,
                                                    std::move(opening), transcript.view());
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    if (!valid_statement(pp, statement)) return false;
    for (const auto* p : {&proof.c_l, &proof.c_o, &proof.c_r, &proof.c_s}) {
        if (!valid_point(*p, pp.group_ctx.get())) return false;
    }
    auto transcript = transcript_for(pp, statement, context);
    const auto alpha = reciprocal_challenge(transcript, pp, proof);
    const auto ch = circuit_challenges(transcript, pp, proof, alpha);
    const auto count = statement.commitments.size();
    const auto rows = circuit(pp, count, ch, reciprocals(alpha));
    const auto e = evaluate(rows, ch, transcript, proof.c_s);

    auto p_s = rows.affine * e.cube;
    for (std::size_t k = 0; k < e.p_n.size(); ++k) {
        p_s += rows.weights[k] * e.p_n[k] * e.p_n[k];
    }

    // Eq. (25). C(tau) = P(tau) + C_S/tau + delta*C_O + tau*C_L
    //                   + tau^2*C_R + 2*tau^3*sum_i lambda^i V_i.
    std::vector<const ECPoint*> points{&proof.c_s, &proof.c_o, &proof.c_l, &proof.c_r};
    ScalarVector scalars{e.inverse, ch.delta, e.tau, e.square};
    const auto factor = e.cube + e.cube;
    for (std::size_t i = 0; i < count; ++i) {
        points.push_back(&statement.commitments[i]);
        scalars.push_back(factor * rows.value_weights[i]);
    }
    return norm_linear::detail::verify_embedded(pp.norm, e.c, ch.rho, p_s, e.p_n,
                                               std::move(points), std::move(scalars),
                                               proof.norm, transcript.view());
}

} // namespace taihang::zkp::range_proofs::bulletproof_plus_plus
