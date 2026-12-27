/****************************************************************************
 * @file      aggregate_range_proof.cpp
 * @brief     Bulletproof range argument for an aggregate commitment.
 *****************************************************************************/

#include <taihang/zkp/range_proofs/aggregate_range_proof.hpp>

#include <openssl/bn.h>

#include <algorithm>
#include <bit>
#include <cstdint>
#include <istream>
#include <limits>
#include <locale>
#include <ostream>
#include <span>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>

#include <taihang/common/check.hpp>
#include <taihang/utility/arithmetic.hpp>
#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

namespace taihang::zkp::range_proofs::aggregate_range {
namespace {

using nizk::multi_exponentiation::detail::ProofContext;
using nizk::multi_exponentiation::detail::commit_vectors;
using nizk::multi_exponentiation::detail::derive_generator;
using nizk::multi_exponentiation::detail::dot;
using nizk::multi_exponentiation::detail::folding_rounds;
using nizk::multi_exponentiation::detail::powers;
using nizk::multi_exponentiation::detail::require;

using ScalarVector = std::vector<ZnElement>;

ScalarVector compute_s(const ScalarVector& x_square,
                       const ScalarVector& x_inverse,
                       const Zn* ring,
                       std::size_t vector_length) {
    // The coefficient of the first generator is s[0] = product_r x_r^(-1).
    // Choosing the right half in round r replaces x_r^(-1) by x_r.
    ScalarVector s(vector_length, ring->get_one());

    for (const ZnElement& inverse : x_inverse) {
        s[0] *= inverse;
    }

    // The first fold corresponds to the most significant index bit.
    // Clearing the highest set bit gives an earlier coefficient that differs by a factor x_r^2.
    for (std::size_t i = 1; i < vector_length; ++i) {
        const auto highest_bit = static_cast<std::size_t>(std::bit_width(i) - 1);

        const std::size_t predecessor = i - (std::size_t{1} << highest_bit);
        const std::size_t challenge_index = x_square.size() - 1 - highest_bit;
        s[i] = s[predecessor] * x_square[challenge_index];
    }

    return s;
}

/** Invert a vector of nonzero scalars with one field inversion. */
ScalarVector batch_invert(const ScalarVector& input, const Zn* ring) {
    if (input.empty()) {
        return {};
    }

    ScalarVector prefix(input.size(), ring->get_one());
    ZnElement product = ring->get_one();
    for (std::size_t i = 0; i < input.size(); ++i) {
        prefix[i] = product;
        product *= input[i];
    }

    // At step i the accumulator holds the inverse of the product through i.
    // Multiplying by the preceding prefix product gives the inverse of entry i.
    ZnElement product_inverse = product.inv();
    ScalarVector result(input.size(), ring->get_zero());
    for (std::size_t i = input.size(); i-- > 0;) {
        result[i] = product_inverse * prefix[i];
        product_inverse *= input[i];
    }
    return result;
}

using taihang::arithmetic::is_pow2;
namespace inner_product = taihang::zkp::range_proofs::inner_product;

std::size_t padded_length(std::size_t bits, std::size_t count) {
    if (!is_pow2(bits) || count == 0 ||
        bits > std::numeric_limits<std::size_t>::max() / count) {
        return 0;
    }

    // Pad the concatenated bit vector to the next power of two.
    // The offset of value j remains j*range_bits.
    std::size_t length = 1;
    while (length < bits * count) {
        if (length > (std::numeric_limits<std::size_t>::max() - 4) / 4) {
            return 0;
        }
        length *= 2;
    }
    return length;
}

bool valid_dimensions(const PublicParameters& pp) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    return pp.group_ctx && pp.ring_ctx && pp.curve_id == pp.group_ctx->curve_id &&
           pp.ring_ctx->modulus == pp.group_ctx->order && pp.vector_length > 0 &&
           pp.range_bits < pp.ring_ctx->modulus.get_bit_length() &&
           pp.vector_length == padded_length(pp.range_bits, pp.value_count) &&
           pp.rounds < sizeof(std::size_t) * 8 &&
           (std::size_t{1} << pp.rounds) == pp.vector_length &&
           pp.vector_g.size() == pp.vector_length && pp.vector_h.size() == pp.vector_length &&
           ctx.point(pp.g) && ctx.point(pp.h) && ctx.point(pp.u) &&
           !pp.g.is_at_infinity() && !pp.h.is_at_infinity() && !pp.u.is_at_infinity();
}

bool valid_generators(const PublicParameters& pp) {
    const auto generator = [&](const ECPoint& p) {
        return p.group_ctx == pp.group_ctx.get() && p.pt_ptr && !p.is_at_infinity();
    };
    return std::all_of(pp.vector_g.begin(), pp.vector_g.end(), generator) &&
           std::all_of(pp.vector_h.begin(), pp.vector_h.end(), generator);
}

ZnElement challenge(std::string_view transcript, const Zn& ring) {
    const auto* bytes = reinterpret_cast<const std::uint8_t*>(transcript.data());
    ZnElement result = hash_to_zn(bytes, transcript.size(), ring);
    if (result.value.is_zero()) {
        result = ring.get_one();
    }
    return result;
}

std::string initial_transcript(const PublicParameters& pp,
                               const Statement* statement,
                               std::string_view context) {
    std::ostringstream out;
    out.imbue(std::locale::classic());
    out << "taihang/aggregate-range/v1/" << (statement ? "weighted/" : "delayed/")
        << pp.curve_id << '/' << pp.range_bits << '/' << pp.value_count << '/'
        << context.size() << '/' << context << pp.g << pp.h << pp.u;

    // A public V and its weights precede A and S in the transcript.
    // In prove_delayed(), A and S determine the challenge z used to construct V.
    if (statement) {
        out << statement->aggregate;
        for (const auto& weight : statement->weights) {
            out << weight;
        }
    }
    return out.str();
}

bool valid_weights(const PublicParameters& pp, const Statement& statement) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    if (statement.weights.size() != pp.value_count || !ctx.point(statement.aggregate)) {
        return false;
    }
    for (const ZnElement& weight : statement.weights) {
        if (!ctx.scalar(weight) || weight.value.is_zero()) {
            return false;
        }
    }
    return true;
}

/** Expand the weight of each value into the coefficients of its binary representation. */
ScalarVector bit_coefficients(const PublicParameters& pp,
                              const ScalarVector& weights,
                              const ZnElement& factor) {
    // For bit i of value j, d_{j*b+i} = factor*w_j*2^i.
    // Thus <a_L, d> equals factor*sum_j w_j*v_j.
    // The coefficients of the padding bits are zero.
    ScalarVector result(pp.vector_length, pp.ring_ctx->get_zero());
    for (std::size_t j = 0; j < pp.value_count; ++j) {
        const auto offset = j * pp.range_bits;
        result[offset] = factor * weights[j];
        for (std::size_t bit = 1; bit < pp.range_bits; ++bit) {
            const auto& previous = result[offset + bit - 1];
            result[offset + bit] = previous + previous;
        }
    }
    return result;
}

inner_product::PublicParameters inner_parameters(const PublicParameters& pp) {
    inner_product::PublicParameters ip;
    ip.curve_id = pp.curve_id;
    ip.vector_length = pp.vector_length;
    ip.rounds = pp.rounds;
    ip.group_ctx = pp.group_ctx;
    ip.ring_ctx = pp.ring_ctx;
    ip.g = pp.vector_g;
    ip.h = pp.vector_h;
    ip.u = pp.u;
    return ip;
}

ECPoint inner_statement(const PublicParameters& pp,
                        const Proof& proof,
                        const inner_product::PublicParameters& ip,
                        const ScalarVector& inverse_y,
                        const ScalarVector& coefficients,
                        const ZnElement& z,
                        const ZnElement& x,
                        const ZnElement& e) {
    const std::size_t length = pp.vector_length;

    // With H'_i = H_i*y^(-i), 
    // the public point for the inner-product argument is
    //
    //   A + x*S - h*mu - z*sum_i G_i
    //       + sum_i H_i*(z + d_i*y^(-i)) + u*e*t.
    //
    // Here h blinds A and S, whereas g blinds T1 and T2.
    std::vector<const ECPoint*> points(2 * length + 4, nullptr);
    ScalarVector scalars(points.size(), pp.ring_ctx->get_zero());
    for (std::size_t i = 0; i < length; ++i) {
        points[i] = &ip.g[i];
        scalars[i] = -z;
        points[length + i] = &ip.h[i];
        scalars[length + i] = z + inverse_y[i] * coefficients[i];
    }
    points[2 * length] = &proof.a;
    scalars[2 * length] = pp.ring_ctx->get_one();
    points[2 * length + 1] = &proof.s;
    scalars[2 * length + 1] = x;
    points[2 * length + 2] = &pp.h;
    scalars[2 * length + 2] = -proof.mu;
    points[2 * length + 3] = &ip.u;
    scalars[2 * length + 3] = e * proof.t;
    return ec_point_msm(points, scalars);
}

inner_product::Witness evaluate(detail::Polynomial&& polynomial,
                                const ZnElement& x,
                                const ZnElement& blinding,
                                Proof& proof) {
    // Evaluate l(X) and r(X) at x.
    // The blinding factor of V already includes the common multiplier used in d.
    for (std::size_t i = 0; i < polynomial.l0.size(); ++i) {
        polynomial.l0[i] += polynomial.l1[i] * x;
        polynomial.r0[i] += polynomial.r1[i] * x;
    }
    proof.t = dot(polynomial.l0, polynomial.r0);
    proof.taux = polynomial.tau1 * x + polynomial.tau2 * x * x + blinding;
    proof.mu = polynomial.alpha + polynomial.rho * x;
    return {std::move(polynomial.l0), std::move(polynomial.r0)};
}

DelayedProof prove_impl(const PublicParameters& pp,
                        const Statement* statement,
                        const ScalarVector& values,
                        const ZnElement& randomness,
                        const ScalarVector* per_value_randomness,
                        std::string_view context) {
    require(valid_dimensions(pp),
            "aggregate-range parameter dimensions mismatch");
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    require(values.size() == pp.value_count && ctx.scalar(randomness) &&
                (!per_value_randomness || ctx.scalars(*per_value_randomness)),
            "aggregate-range invalid witness");
    require(!statement || valid_weights(pp, *statement),
            "aggregate-range invalid weights");
    DelayedProof proof = initialize_delayed_proof(pp);
    auto state = detail::prepare(pp, values, proof);
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << initial_transcript(pp, statement, context) << proof.a << proof.s;
    const ZnElement y = challenge(transcript.view(), *pp.ring_ctx);
    transcript << y;
    const ZnElement z = challenge(transcript.view(), *pp.ring_ctx);
    transcript << z;

    // The polynomial equation contains z^2*V for a public weighted sum.
    // In prove_delayed() the weights z^(j+2) already include z^2.
    ScalarVector weights;
    ZnElement aggregate_r = randomness;
    const ZnElement factor = statement ? z * z : pp.ring_ctx->get_one();
    if (statement) {
        weights = statement->weights;
        proof.aggregate = statement->aggregate;
    } else {
        weights = powers(pp.value_count, z);
        for (ZnElement& weight : weights) {
            weight *= z * z;
        }

        // Compute V with one MSM from sum_j w_j*r_j and sum_j w_j*v_j.
        aggregate_r = dot(weights, *per_value_randomness);
        proof.aggregate =
            ec_point_msm(pp.g, aggregate_r, pp.h, dot(weights, values));
    }

    // Include the newly computed V before deriving x.
    // A public V already entered the transcript before y and z.
    if (!statement) {
        transcript << proof.aggregate;
    }
    auto polynomial = detail::commit(pp, std::move(state), weights, y, z, factor, proof);
    transcript << proof.t1 << proof.t2;
    const ZnElement x = challenge(transcript.view(), *pp.ring_ctx);
    auto witness = evaluate(std::move(polynomial), x, factor * aggregate_r, proof);

    // Derive e after the scalar responses are fixed.
    // The standalone inner-product proof also includes its public point in the transcript.
    transcript << x << proof.taux << proof.mu << proof.t;
    const ZnElement e = challenge(transcript.view(), *pp.ring_ctx);
    const ScalarVector inverse_y = powers(pp.vector_length, y.inv());
    const inner_product::PublicParameters ip = inner_parameters(pp);
    const ScalarVector coefficients = bit_coefficients(pp, weights, factor);
    const ECPoint p =
        inner_statement(pp, proof, ip, inverse_y, coefficients, z, x, e);
    proof.inner_product = detail::prove_scaled_inner_product(
        ip,
        {p},
        witness,
        inverse_y,
        e,
        transcript.view());
    return proof;
}

bool verify_impl(const PublicParameters& pp,
                 const Statement* statement,
                 const Proof& proof,
                 std::string_view context,
                 const ECPoint* delayed_aggregate = nullptr) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    if (!detail::valid_proof(pp, proof) || !valid_generators(pp) ||
        (statement && !valid_weights(pp, *statement)) ||
        (!statement && (!delayed_aggregate || !ctx.point(*delayed_aggregate)))) {
        return false;
    }
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << initial_transcript(pp, statement, context) << proof.a << proof.s;
    const ZnElement y = challenge(transcript.view(), *pp.ring_ctx);
    transcript << y;
    const ZnElement z = challenge(transcript.view(), *pp.ring_ctx);
    transcript << z;
    ScalarVector weights =
        statement ? statement->weights : powers(pp.value_count, z);
    if (!statement) {
        for (ZnElement& weight : weights) {
            weight *= z * z;
        }
    }
    const ZnElement factor = statement ? z * z : pp.ring_ctx->get_one();
    const ScalarVector coefficients = bit_coefficients(pp, weights, factor);
    const ScalarVector y_power = powers(pp.vector_length, y);
    ZnElement sum_y = pp.ring_ctx->get_zero();
    ZnElement sum_coefficients = pp.ring_ctx->get_zero();
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        sum_y += y_power[i];
        sum_coefficients += coefficients[i];
    }

    // For a_R = a_L - 1^n the constant coefficient is
    //
    //   t(0) = (z - z^2)*sum_i y^i - z*sum_i d_i + <a_L, d>.
    //
    // The first sum includes every padded coordinate. Its d_i is zero.
    const ZnElement delta = (z - z * z) * sum_y - z * sum_coefficients;
    const ECPoint& aggregate =
        statement ? statement->aggregate : *delayed_aggregate;
    if (!statement) {
        transcript << aggregate;
    }
    transcript << proof.t1 << proof.t2;
    const ZnElement x = challenge(transcript.view(), *pp.ring_ctx);

    // Check the polynomial equation
    //
    //   g*taux + h*(t - delta) = factor*V + x*T1 + x^2*T2.
    //
    // The inner-product proof relates t to the bit vectors committed in A.
    if (!ec_point_msm({pp.g, pp.h, aggregate, proof.t1, proof.t2},
                      {proof.taux, proof.t - delta, -factor, -x, -x * x})
             .is_at_infinity()) {
        return false;
    }
    transcript << x << proof.taux << proof.mu << proof.t;
    const ZnElement e = challenge(transcript.view(), *pp.ring_ctx);
    const ScalarVector inverse_y = powers(pp.vector_length, y.inv());
    const inner_product::PublicParameters ip = inner_parameters(pp);
    const ECPoint p =
        inner_statement(pp, proof, ip, inverse_y, coefficients, z, x, e);
    return detail::verify_scaled_inner_product(
        ip, {p}, proof.inner_product, inverse_y, e, transcript.view());
}

// Reconstruct the folding challenges in transcript order. 
// The same coefficients apply to a standalone inner product 
// and to the embedded range equation.
struct FoldingWeights {
    ScalarVector square;
    ScalarVector inverse;
    ScalarVector s;
};

FoldingWeights folding_weights(std::ostringstream& transcript,
                               const inner_product::Proof& proof,
                               const Zn& ring,
                               std::size_t length,
                               std::ostream* encoding = nullptr,
                               std::span<ZnElement> denominators = {}) {
    const auto rounds = proof.left.size();
    ScalarVector x(rounds + denominators.size(), ring.get_zero());
    ScalarVector square(rounds, ring.get_zero());
    const auto offset = transcript.view().size();
    for (std::size_t i = 0; i < rounds; ++i) {
        transcript << proof.left[i] << proof.right[i];
        x[i] = challenge(transcript.view(), ring);
        square[i] = x[i] * x[i];
    }

    // The transcript interleaves L_i and R_i. 
    // The proof encoding contains all L_i followed by all R_i, 
    // with one count for the two vectors.
    if (encoding) {
        nizk::multi_exponentiation::detail::write_count(*encoding, rounds);
        if (rounds != 0) {
            const auto size = proof.left.front().group_ctx->get_point_byte_len();
            const auto pairs = transcript.view().substr(offset);
            for (std::size_t side = 0; side < 2; ++side) {
                for (std::size_t i = 0; i < rounds; ++i) {
                    *encoding << pairs.substr((2 * i + side) * size, size);
                }
            }
        }
        *encoding << proof.a << proof.b;
    }
    // Invert the range challenge y and the selection factor x_1^m 
    // with the folding challenges. 
    // Only the latter enter the vector s.
    std::copy(denominators.begin(), denominators.end(), x.begin() + rounds);
    auto inverse = batch_invert(x, &ring);
    for (std::size_t i = 0; i < denominators.size(); ++i) {
        denominators[i] = std::move(inverse[rounds + i]);
    }
    inverse.resize(rounds);
    auto s = compute_s(square, inverse, &ring, length);
    return {std::move(square), std::move(inverse), std::move(s)};
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t range_bits,
                       std::size_t value_count) {
    std::shared_ptr<ECGroup> group = std::make_shared<ECGroup>(curve_id);
    std::shared_ptr<Zn> ring = std::make_shared<Zn>(group->order);
    const ECPoint h =
        derive_generator("taihang/aggregate-range/base-h", *group);
    const ECPoint u =
        derive_generator("taihang/aggregate-range/base-u", *group);
    return setup(
        group, ring, range_bits, value_count, group->get_generator(), h, u);
}

PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       std::size_t range_bits,
                       std::size_t value_count,
                       const ECPoint& g,
                       const ECPoint& h,
                       const ECPoint& u) {
    require(group_ctx && ring_ctx &&
            ring_ctx->modulus == group_ctx->order,
            "aggregate-range invalid contexts");
    const std::size_t length = padded_length(range_bits, value_count);
    require(length > 0 &&
            range_bits < ring_ctx->modulus.get_bit_length(),
            "aggregate-range invalid dimensions or range width");
    for (const ECPoint* base : {&g, &h, &u}) {
        require(base->group_ctx == group_ctx.get() && base->pt_ptr &&
                base->is_on_curve() && !base->is_at_infinity(),
                "aggregate-range invalid base");
    }
    PublicParameters pp{
        group_ctx->curve_id,
        range_bits,
        value_count,
        length,
        folding_rounds(length),
        group_ctx,
        ring_ctx,
        g,
        h,
        u,
        std::vector<ECPoint>(length, ECPoint(group_ctx)),
        std::vector<ECPoint>(length, ECPoint(group_ctx))
    };

    // Derive a generator pair for every padded coordinate.
    // In the padded part A commits to (0, -1) and S still commits to two random masks.
    for (std::size_t i = 0; i < length; ++i) {
        pp.vector_g[i] = derive_generator("taihang/aggregate-range/vector-g/" +
                                              std::to_string(i),
                                          *group_ctx);
        pp.vector_h[i] = derive_generator("taihang/aggregate-range/vector-h/" +
                                              std::to_string(i),
                                          *group_ctx);
    }
    return pp;
}

bool Proof::operator==(const Proof& other) const {
    return a == other.a && s == other.s && t1 == other.t1 && t2 == other.t2 &&
           taux == other.taux && mu == other.mu && t == other.t &&
           inner_product == other.inner_product;
}

// The number of L/R pairs follows from the padded length.
// Initialize the proof with the same public parameters before reading it.
std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    os << proof.a << proof.s << proof.t1 << proof.t2 << proof.taux << proof.mu << proof.t;
    return detail::write_inner_product(os, proof.inner_product);
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    is >> proof.a >> proof.s >> proof.t1 >> proof.t2 >> proof.taux >>
        proof.mu >> proof.t;
    if (is) {
        detail::read_inner_product(is, proof.inner_product);
    }
    return is;
}

bool DelayedProof::operator==(const DelayedProof& other) const {
    return Proof::operator==(other) && aggregate == other.aggregate;
}

// Only the delayed proof carries V. 
// In the public case it is supplied in the statement.
std::ostream& operator<<(std::ostream& os, const DelayedProof& proof) {
    os << proof.a << proof.s << proof.aggregate << proof.t1 << proof.t2
       << proof.taux << proof.mu << proof.t;
    return detail::write_inner_product(os, proof.inner_product);
}

std::istream& operator>>(std::istream& is, DelayedProof& proof) {
    is >> proof.a >> proof.s >> proof.aggregate >> proof.t1 >> proof.t2 >>
        proof.taux >> proof.mu >> proof.t;
    if (is) {
        detail::read_inner_product(is, proof.inner_product);
    }
    return is;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    return prove_impl(
        pp, &statement, witness.values, witness.randomness, nullptr, context);
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    return verify_impl(pp, &statement, proof, context);
}

DelayedProof prove_delayed(const PublicParameters& pp,
                           const ScalarVector& values,
                           const ScalarVector& randomness,
                           std::string_view context) {
    require(pp.ring_ctx && randomness.size() == pp.value_count,
            "aggregate-range randomness length mismatch");
    return prove_impl(
        pp, nullptr, values, pp.ring_ctx->get_zero(), &randomness, context);
}

bool verify_delayed(const PublicParameters& pp,
                    const DelayedProof& proof,
                    std::string_view context) {
    return verify_impl(pp, nullptr, proof, context, &proof.aggregate);
}

// The heterogeneous range proof needs the coefficients of V
// for its additional homomorphism equation.
// It also checks the range proof separately.
ScalarVector delayed_weights(const PublicParameters& pp,
                             const DelayedProof& proof,
                             std::string_view context) {
    require(valid_dimensions(pp),
            "aggregate-range parameter dimensions mismatch");

    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    require(ctx.point(proof.a) && ctx.point(proof.s), "invalid aggregate-range commitments");

    // Reconstruct z from A and S before including V in the transcript.
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << initial_transcript(pp, nullptr, context) << proof.a << proof.s;
    const ZnElement y = challenge(transcript.view(), *pp.ring_ctx);
    transcript << y;
    const ZnElement z = challenge(transcript.view(), *pp.ring_ctx);
    ScalarVector result = powers(pp.value_count, z);
    for (ZnElement& weight : result) {
        weight *= z * z;
    }
    return result;
}

// Each inner-product round halves the padded vector
// and contributes one pair of points to the proof.
Proof initialize_proof(const PublicParameters& pp) {
    require(valid_dimensions(pp), "aggregate-range parameter dimensions mismatch");
    const ECPoint point(pp.group_ctx);
    const ZnElement scalar(pp.ring_ctx);
    const std::vector<ECPoint> rounds(pp.rounds, point);
    return {point, point, point, point, scalar, scalar, scalar,
            {rounds, rounds, scalar, scalar}};
}

DelayedProof initialize_delayed_proof(const PublicParameters& pp) {
    return {initialize_proof(pp), ECPoint(pp.group_ctx)};
}

namespace detail {

// Use the same count encoding for an embedded inner-product proof and its parent.
// The standalone inner-product stream uses the host byte order.
std::ostream& write_inner_product(std::ostream& os, const inner_product::Proof& proof) {
    return nizk::multi_exponentiation::detail::write_point_vectors(os, {proof.left, proof.right})
        << proof.a << proof.b;
}

std::istream& read_inner_product(std::istream& is, inner_product::Proof& proof) {
    if (nizk::multi_exponentiation::detail::read_point_vectors(is, {proof.left, proof.right})) {
        is >> proof.a >> proof.b;
    }
    return is;
}

bool valid_proof(const PublicParameters& pp, const Proof& proof) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    const auto& ip = proof.inner_product;
    return valid_dimensions(pp) && ip.left.size() == pp.rounds && ip.right.size() == pp.rounds &&
           ctx.point(proof.a) && ctx.point(proof.s) && ctx.point(proof.t1) && ctx.point(proof.t2) &&
           ctx.scalar(proof.taux) && ctx.scalar(proof.mu) && ctx.scalar(proof.t) &&
           ctx.points(ip.left) && ctx.points(ip.right) && ctx.scalar(ip.a) && ctx.scalar(ip.b);
}

ProverState prepare(const PublicParameters& pp, const ScalarVector& values, Proof& proof) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    require(valid_dimensions(pp) && valid_generators(pp) &&
            values.size() == pp.value_count && ctx.scalars(values),
            "aggregate-range invalid values or dimensions");
    const ZnElement zero = pp.ring_ctx->get_zero();
    const ZnElement one = pp.ring_ctx->get_one();
    ProverState state{
        ScalarVector(pp.vector_length, zero),
        ScalarVector(pp.vector_length, -one),
        gen_random_znelement_vector(pp.ring_ctx, pp.vector_length),
        gen_random_znelement_vector(pp.ring_ctx, pp.vector_length),
        pp.ring_ctx->gen_random(),
        pp.ring_ctx->gen_random()
    };

    // Encode each value in little-endian order.
    // The unused coordinates have (a_L, a_R) = (0, -1) and independent masks.
    for (std::size_t j = 0; j < pp.value_count; ++j) {
        for (std::size_t bit = 0; bit < pp.range_bits; ++bit) {
            const std::size_t index = j * pp.range_bits + bit;
            state.a_left[index] =
                BN_is_bit_set(values[j].value.bn_ptr, static_cast<int>(bit))
                    ? one
                    : zero;
            state.a_right[index] = state.a_left[index] - one;
        }
    }

    // A and S commit to the bit vectors and their masks before the parent derives any weights.
    // Both commitments use h as their blinding base.
    proof.a = commit_vectors(pp.vector_g,
                             pp.vector_h,
                             pp.h,
                             state.a_left,
                             state.a_right,
                             state.alpha);
    proof.s = commit_vectors(
        pp.vector_g, pp.vector_h, pp.h, state.s_left, state.s_right, state.rho);
    return state;
}

Polynomial commit(const PublicParameters& pp,
                  ProverState&& state,
                  const ScalarVector& weights,
                  const ZnElement& y,
                  const ZnElement& z,
                  const ZnElement& factor,
                  Proof& proof) {
    const auto coefficients = bit_coefficients(pp, weights, factor);
    const auto y_power = powers(pp.vector_length, y);
    Polynomial poly{std::move(state.a_left), std::move(state.s_left),
                    std::move(state.a_right), std::move(state.s_right),
                    state.alpha, state.rho,
                    pp.ring_ctx->gen_random(), pp.ring_ctx->gen_random()};

    // The vector polynomials in Figure 3 have coordinates
    //
    //   l_i(X) = a_Li - z + s_Li*X,
    //   r_i(X) = y^i*(a_Ri + z + s_Ri*X) + d_i.
    //
    // The coefficients d_i account for the weighted binary decompositions.
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        poly.l0[i] -= z;
        poly.r0[i] = y_power[i] * (poly.r0[i] + z) + coefficients[i];
        poly.r1[i] *= y_power[i];
    }

    // The public aggregate and delta determine t(0).
    // Commit to the linear and quadratic coefficients of t(X) = <l(X), r(X)>.
    proof.t1 = ec_point_msm(pp.g, poly.tau1, pp.h,
                            dot(poly.l1, poly.r0) + dot(poly.l0, poly.r1));
    proof.t2 = ec_point_msm(pp.g, poly.tau2, pp.h, dot(poly.l1, poly.r1));
    return poly;
}

void respond(const PublicParameters& pp,
             Polynomial&& polynomial,
             const ZnElement& aggregate_r,
             const ZnElement& y,
             const ZnElement& z,
             const ZnElement& x,
             Proof& proof,
             std::string_view context) {
    // Figure 5 supplies the blinding factor gamma after division by x_1^m.
    // Append the scalar responses and the inner-product proof to the parent transcript.
    const auto witness = evaluate(std::move(polynomial), x, z * z * aggregate_r, proof);
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << context << proof.taux << proof.mu << proof.t;
    const ZnElement e = challenge(transcript.view(), *pp.ring_ctx);
    proof.inner_product = inner_product::detail::prove_embedded(
        inner_parameters(pp), witness, powers(pp.vector_length, y.inv()), e, transcript.view());
}

bool verify_embedded(const PublicParameters& pp,
                     const std::vector<const ECPoint*>& aggregate_points,
                     const ScalarVector& aggregate_scalars,
                     const ScalarVector& weights,
                     const ZnElement& y,
                     const ZnElement& z,
                     const ZnElement& x,
                     const Proof& proof,
                     std::string_view context) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    if (!valid_proof(pp, proof)) {
        return false;
    }
    for (const ECPoint* point : aggregate_points) {
        if (!point || !ctx.point(*point)) {
            return false;
        }
    }
    return verify_selected(pp, aggregate_points, aggregate_scalars, weights, y, z, x, proof, context);
}

// An explicit aggregate, or one shared by two range equations,
// already has the normalized coefficients of V.
bool verify_selected(const PublicParameters& pp,
                     const std::vector<const ECPoint*>& aggregate_points,
                     const ScalarVector& aggregate_scalars,
                     const ScalarVector& weights,
                     const ZnElement& y,
                     const ZnElement& z,
                     const ZnElement& x,
                     const Proof& proof,
                     std::string_view context) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    if (aggregate_points.empty() || aggregate_points.size() != aggregate_scalars.size() ||
        !ctx.scalars(aggregate_scalars)) {
        return false;
    }
    const auto append = [&](const ZnElement& scale, auto& points, auto& scalars) {
        points = aggregate_points;
        scalars = aggregate_scalars;
        for (auto& scalar : scalars) {
            scalar *= scale;
        }
        return true;
    };
    return verify_selected(pp, append, weights, y, z, x, proof, context);
}

bool verify_selected(const PublicParameters& pp,
                     const AppendAggregate& append,
                     const ScalarVector& weights,
                     const ZnElement& y,
                     const ZnElement& z,
                     const ZnElement& x,
                     const Proof& proof,
                     std::string_view context,
                     const ZnElement* divisor) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    if (!append || !valid_generators(pp) || weights.size() != pp.value_count ||
        (divisor && (!ctx.scalar(*divisor) || divisor->value.is_zero())) ||
        !ctx.scalar(y) || y.value.is_zero() ||
        !ctx.scalar(z) || z.value.is_zero() || !ctx.scalar(x) || x.value.is_zero()) {
        return false;
    }
    for (const ZnElement& weight : weights) {
        if (!ctx.scalar(weight) || weight.value.is_zero()) {
            return false;
        }
    }
    const ZnElement zero = pp.ring_ctx->get_zero();
    const ZnElement one = pp.ring_ctx->get_one();
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << context;

    // The verification equation contains z^2*V.
    // Apply the same z^2 to every bit coefficient in d.
    const ZnElement z_square = z * z;
    const ScalarVector coefficients = bit_coefficients(pp, weights, z_square);
    const ScalarVector y_power = powers(pp.vector_length, y);
    ZnElement sum_y = zero;
    ZnElement sum_coefficients = zero;
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        sum_y += y_power[i];
        sum_coefficients += coefficients[i];
    }
    const ZnElement delta = (z - z_square) * sum_y - z * sum_coefficients;
    transcript << proof.taux << proof.mu << proof.t;
    const ZnElement e = challenge(transcript.view(), *pp.ring_ctx);

    // Reconstruct the folding challenges from the parent transcript and the L/R pairs.
    // Reversing the s-vector gives the inverse coefficients for H.
    ScalarVector denominators{y};
    if (divisor) {
        denominators.push_back(*divisor);
    }
    const auto [ip_square, ip_inverse, ip_s] = folding_weights(
        transcript, proof.inner_product, *pp.ring_ctx, pp.vector_length, nullptr, denominators);
    const auto inverse_y = powers(pp.vector_length, denominators[0]);
    // Both final scalars enter the transcript before the batching challenge.
    transcript << proof.inner_product.a << proof.inner_product.b;
    const ZnElement batch = challenge(transcript.view(), *pp.ring_ctx);

    // Multiply the polynomial equation
    //
    //   z^2*V + h*(delta - t) + x*T1 + x^2*T2 - g*taux = 0
    //
    // by the batching scalar. The inner-product equation contributes h*mu on the same base.
    // For V = G / x_1^m, apply batch*z^2 / x_1^m to the k selection weights.
    auto factor = batch * z_square;
    if (divisor) {
        factor *= denominators[1];
    }
    std::vector<const ECPoint*> points;
    ScalarVector scalars;
    if (!append(factor, points, scalars) || points.empty() || points.size() != scalars.size() ||
        !ctx.scalars(scalars) ||
        !std::all_of(points.begin(), points.end(), [&](const ECPoint* point) {
            return point && point->pt_ptr && point->group_ctx == pp.group_ctx.get();
        })) {
        return false;
    }
    const std::size_t length = pp.vector_length;
    std::size_t cursor = points.size();
    points.resize(cursor + 2 * length + 2 * pp.rounds + 7, nullptr);
    scalars.resize(points.size(), zero);
    points[cursor] = &pp.h;
    scalars[cursor++] = batch * (delta - proof.t) + proof.mu;
    points[cursor] = &proof.t1;
    scalars[cursor++] = batch * x;
    points[cursor] = &proof.t2;
    scalars[cursor++] = batch * x * x;

    // Subtract the public point of the inner-product argument.
    // This changes the signs of the G and H coefficients in inner_statement().
    for (std::size_t i = 0; i < length; ++i) {
        points[cursor] = &pp.vector_g[i];
        scalars[cursor++] = ip_s[i] * proof.inner_product.a + z;
    }
    for (std::size_t i = 0; i < length; ++i) {
        points[cursor] = &pp.vector_h[i];
        scalars[cursor++] =
            inverse_y[i] * (ip_s[length - 1 - i] * proof.inner_product.b - coefficients[i]) - z;
    }
    points[cursor] = &proof.a;
    scalars[cursor++] = -one;
    points[cursor] = &proof.s;
    scalars[cursor++] = -x;
    points[cursor] = &pp.u;
    scalars[cursor++] =
        e * (proof.inner_product.a * proof.inner_product.b - proof.t);

    // The folded public point includes x_r^2*L_r + x_r^(-2)*R_r for round r.
    for (std::size_t round = 0; round < pp.rounds; ++round) {
        points[cursor] = &proof.inner_product.left[round];
        scalars[cursor++] = -ip_square[round];
        points[cursor] = &proof.inner_product.right[round];
        scalars[cursor++] = -ip_inverse[round] * ip_inverse[round];
    }
    const ZnElement generator_scalar = -batch * proof.taux;
    points[cursor] = &pp.g;
    scalars[cursor++] = generator_scalar;
    TAIHANG_ASSERT(cursor == points.size(), "embedded range MSM size mismatch");

    // The fixed-base MSM applies only when g is the curve generator.
    if (pp.g == pp.group_ctx->get_generator()) {
        points.pop_back();
        scalars.pop_back();
        return ec_point_msm_with_generator(generator_scalar, points, scalars)
            .is_at_infinity();
    }
    return ec_point_msm(points, scalars).is_at_infinity();
}

inner_product::Proof prove_scaled_inner_product(const inner_product::PublicParameters& pp,
                                                const inner_product::Statement& statement,
                                                const inner_product::Witness& witness,
                                                const std::vector<ZnElement>& h_factors,
                                                const ZnElement& u_factor,
                                                std::string_view context) {
    if (h_factors.size() != pp.vector_length || pp.h.size() != pp.vector_length) {
        throw std::invalid_argument("inner-product factor dimension mismatch");
    }

    // The standalone transcript includes P before the first L/R pair.
    // The embedded prover applies the factors in the first fold.
    std::ostringstream transcript;
    transcript << context << statement.p;
    return inner_product::detail::prove_embedded(pp, witness, h_factors, u_factor,
                                                 transcript.view());
}

bool verify_scaled_inner_product(const inner_product::PublicParameters& pp,
                                 const inner_product::Statement& statement,
                                 const inner_product::Proof& proof,
                                 const ScalarVector& h_factors,
                                 const ZnElement& u_factor,
                                 std::string_view context,
                                 std::ostream* encoding) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    const auto n = pp.vector_length;
    if (!n || pp.rounds >= std::numeric_limits<std::size_t>::digits ||
        (std::size_t{1} << pp.rounds) != n || pp.g.size() != n || pp.h.size() != n ||
        h_factors.size() != n || proof.left.size() != pp.rounds ||
        proof.right.size() != pp.rounds ||
        !ctx.point(statement.p) || !ctx.points(proof.left) || !ctx.points(proof.right) ||
        !ctx.scalar(proof.a) || !ctx.scalar(proof.b) ||
        !ctx.scalars(h_factors) || !ctx.scalar(u_factor)) {
        return false;
    }
    std::ostringstream transcript;
    transcript << context << statement.p;
    const auto [square, inverse, s] =
        folding_weights(transcript, proof, *pp.ring_ctx, n, encoding);

    // Check the folded opening in the original basis. 
    // The coefficient of H_i is b*s_i^(-1)*h_factors[i],
    // where s_i^(-1) = s_{n-1-i}.
    std::vector<const ECPoint*> points;
    ScalarVector scalars;
    const auto count = 2 * n + 2 * pp.rounds + 1;
    points.reserve(count);
    scalars.reserve(count);
    for (std::size_t i = 0; i < n; ++i) {
        points.push_back(&pp.g[i]);
        scalars.push_back(proof.a * s[i]);
        points.push_back(&pp.h[i]);
        scalars.push_back(proof.b * s[n - 1 - i] * h_factors[i]);
    }
    points.push_back(&pp.u);
    scalars.push_back(proof.a * proof.b * u_factor);

    // Move x_i^2*L_i + x_i^(-2)*R_i to the left and compare with P.
    for (std::size_t i = 0; i < pp.rounds; ++i) {
        points.push_back(&proof.left[i]);
        scalars.push_back(-square[i]);
        points.push_back(&proof.right[i]);
        scalars.push_back(-inverse[i] * inverse[i]);
    }
    return ec_point_msm(points, scalars) == statement.p;
}

} // namespace detail

} // namespace taihang::zkp::range_proofs::aggregate_range
