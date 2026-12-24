/****************************************************************************
 * @file      aggregate_bullet_proof_plus_plus.cpp
 * @brief     Bulletproofs++ range argument for an aggregate commitment.
 *****************************************************************************/

#include <taihang/zkp/range_proofs/aggregate_bullet_proof_plus_plus.hpp>

#include <algorithm>
#include <limits>
#include <locale>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <utility>

namespace taihang::zkp::range_proofs::aggregate_bulletproof_plus_plus {
namespace {

namespace bpp = bulletproof_plus_plus;
using detail::ScalarVector;
using norm_linear::detail::challenge;

// Count columns in one row. To prove positivity, allocate a second row for v_j - 1.
bool valid_dimensions(const PublicParameters& pp, bool positive) {
    const auto& p = pp.circuit;
    return pp.value_count > 0 &&
           pp.value_count <= std::numeric_limits<std::size_t>::max() / 2 &&
           p.max_aggregation == pp.value_count * (positive ? 2 : 1) &&
           bpp::detail::valid_parameters(p, p.max_aggregation);
}

bool valid_point(const ECPoint& point, const PublicParameters& pp) {
    return point.group_ctx == pp.circuit.group_ctx.get() && point.pt_ptr && point.is_on_curve();
}

bool valid_scalar(const ZnElement& x, const PublicParameters& pp) {
    return x.ring_ctx == pp.circuit.ring_ctx.get() && x.value.bn_ptr &&
           x.value.is_non_negative() && x.value < pp.circuit.ring_ctx->modulus;
}

bool valid_statement(const PublicParameters& pp, bool positive, const Statement& statement) {
    return valid_dimensions(pp, positive) && valid_point(statement.aggregate, pp) &&
           statement.weights.size() == pp.value_count &&
           std::all_of(statement.weights.begin(), statement.weights.end(), [&](const ZnElement& w) {
               return valid_scalar(w, pp) && !w.value.is_zero();
           });
}

// The public, delayed and selected aggregates have different transcripts.
// Include the length of the calling protocol's context since it may contain binary data.
void append_parameters(std::ostringstream& out, const PublicParameters& pp,
                       std::string_view mode, std::string_view context) {
    const auto& p = pp.circuit;
    out.imbue(std::locale::classic());
    out << "taihang/aggregate-bulletproof-plus-plus/v1/P-256/" << mode << '/'
        << p.range_bits << '/' << pp.value_count << '/' << p.max_aggregation << '/'
        << context.size() << '/' << context << p.g << p.h;
}

// Use first*z^j for column j. The initial power depends on the calling protocol.
ScalarVector powers(const PublicParameters& pp, const ZnElement& z, ZnElement first) {
    ScalarVector result;
    result.reserve(pp.value_count);
    for (std::size_t j = 0; j < pp.value_count; ++j) {
        result.push_back(first);
        first *= z;
    }
    return result;
}

// The aggregate is computed after z.
// Both the preimage commitment in context and the committed digits must precede this challenge.
ScalarVector bridge_weights(const PublicParameters& pp, const Proof& proof,
                            std::string_view context) {
    if (!valid_dimensions(pp, false) || !valid_point(proof.c_l, pp) ||
        !valid_point(proof.c_o, pp)) {
        return {};
    }
    std::ostringstream out;
    append_parameters(out, pp, "bridge", context);
    out << proof.c_l << proof.c_o;
    const auto z = challenge(out, *pp.circuit.ring_ctx, "z");
    return powers(pp, z, z * z);
}

// Only the first row contributes to V. The commitment to the shifted row follows from V.
ZnElement dot(const PublicParameters& pp, const ScalarVector& weights, const ScalarVector& v) {
    auto sum = pp.circuit.ring_ctx->get_zero();
    for (std::size_t i = 0; i < pp.value_count; ++i) {
        sum += weights[i] * v[i];
    }
    return sum;
}

ECPoint commitment(const PublicParameters& pp, const ScalarVector& weights,
                   const ScalarVector& values, const ZnElement& randomness) {
    return pp.circuit.g * randomness + pp.circuit.h * dot(pp, weights, values);
}

// The positive interval uses two value rows. Both decompositions are fixed before z.
// The same weights give V and V - h*sum_j w_j.
// After C_R the independent challenge lambda combines these two rows as in Eq. (21).
bpp::Statement bind(std::ostringstream& out, const PublicParameters& pp,
                   const Statement& statement, bool positive,
                   std::string_view mode, std::string_view context) {
    append_parameters(out, pp, mode, context);
    for (const auto& w : statement.weights) {
        out << w;
    }
    bpp::Statement inputs{{statement.aggregate}};
    if (positive) {
        const auto& w = statement.weights;
        const auto sum = std::accumulate(w.begin(), w.end(), pp.circuit.ring_ctx->get_zero());
        inputs.commitments.push_back(statement.aggregate - pp.circuit.h * sum);
    }
    for (const auto& point : inputs.commitments) {
        out << point;
    }
    return inputs;
}

void finish(const PublicParameters& pp, const Statement& statement,
            detail::ProverState&& state, const ZnElement& randomness,
            bool positive, Proof& proof, std::string_view mode, std::string_view context) {
    if (!valid_statement(pp, positive, statement) || !valid_scalar(randomness, pp)) {
        throw std::invalid_argument("invalid aggregate Bulletproofs++ opening");
    }
    std::ostringstream transcript;
    const auto inputs = bind(transcript, pp, statement, positive, mode, context);

    // Subtracting h*sum_j w_j changes the committed value and leaves the blinding factor unchanged.
    const bpp::Witness opening{ScalarVector(inputs.commitments.size(), randomness),
                              std::move(state.values)};
    bpp::detail::respond(pp.circuit, inputs, opening, statement.weights,
                        std::move(state.digits), proof, transcript);
}

bool check(const PublicParameters& pp, const Statement& statement, bool positive,
           const Proof& proof, std::string_view mode, std::string_view context) {
    if (!valid_statement(pp, positive, statement)) {
        return false;
    }

    // Reconstruct the same input commitments and row weights before checking the norm argument.
    std::ostringstream transcript;
    const auto inputs = bind(transcript, pp, statement, positive, mode, context);
    return bpp::detail::verify_embedded(pp.circuit, inputs, statement.weights, proof, transcript);
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t range_bits,
                       std::size_t value_count) {
    return {value_count, bpp::setup(curve_id, range_bits, value_count)};
}

PublicParameters setup(const std::shared_ptr<ECGroup>& group,
                       const std::shared_ptr<Zn>& ring,
                       const ECPoint& g,
                       const ECPoint& h,
                       std::size_t range_bits,
                       std::size_t value_count) {
    return detail::setup_selection(group, ring, g, h, range_bits, value_count, false);
}

// The length of the norm vector depends on the number of digits in both rows.
Proof initialize_proof(const PublicParameters& pp) {
    if (!valid_dimensions(pp, false) && !valid_dimensions(pp, true)) {
        throw std::invalid_argument("invalid aggregate Bulletproofs++ dimensions");
    }
    return bpp::initialize_proof(pp.circuit, pp.circuit.max_aggregation);
}

DelayedProof initialize_delayed_proof(const PublicParameters& pp) {
    if (!valid_dimensions(pp, false)) {
        throw std::invalid_argument("invalid delayed Bulletproofs++ dimensions");
    }
    return {ECPoint(pp.circuit.group_ctx), initialize_proof(pp)};
}

// In the delayed case V is part of the proof. The public case takes V as input.
std::ostream& operator<<(std::ostream& os, const DelayedProof& proof) {
    if (!proof.aggregate.pt_ptr || !proof.aggregate.group_ctx ||
        proof.aggregate.group_ctx != proof.argument.c_l.group_ctx) {
        os.setstate(std::ios::failbit);
        return os;
    }
    return os << proof.aggregate << proof.argument;
}

std::istream& operator>>(std::istream& is, DelayedProof& proof) {
    const auto* group = proof.aggregate.group_ctx;
    if (!group || group != proof.argument.c_l.group_ctx) {
        is.setstate(std::ios::failbit);
        return is;
    }

    // Keep the previous aggregate if the following range argument is incomplete.
    ECPoint aggregate(group);
    if (norm_linear::detail::read_point(is, aggregate) && (is >> proof.argument)) {
        proof.aggregate = std::move(aggregate);
    }
    return is;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    // Here the caller supplies V and the weights. No selection challenge is required.
    Proof proof;
    auto state = detail::prepare(pp, witness.values, false, proof);
    finish(pp, statement, std::move(state), witness.randomness, false, proof, "public", context);
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    return check(pp, statement, false, proof, "public", context);
}

DelayedProof prove_delayed(const PublicParameters& pp,
                           const ScalarVector& values,
                           const ScalarVector& randomness,
                           std::string_view context) {
    if (!valid_dimensions(pp, false) || randomness.size() != pp.value_count ||
        !std::all_of(randomness.begin(), randomness.end(),
                     [&](const ZnElement& r) { return valid_scalar(r, pp); })) {
        throw std::invalid_argument("invalid bridge blinding factors");
    }

    // First commit to the digits and their multiplicities.
    // Derive z only after C_L and C_O are fixed.
    Proof proof;
    auto state = detail::prepare(pp, values, false, proof);
    auto weights = bridge_weights(pp, proof, context);
    if (weights.empty()) {
        throw std::invalid_argument("invalid bridge commitments");
    }

    // By linearity, V = sum_j w_j*(g*r_j + h*v_j) has blinding factor sum_j w_j*r_j.
    // This computes V without forming the individual commitments.
    const auto r = dot(pp, weights, randomness);
    const auto v = commitment(pp, weights, values, r);
    finish(pp, {v, std::move(weights)}, std::move(state), r, false, proof, "delayed", context);
    return {v, std::move(proof)};
}

bool verify_delayed(const PublicParameters& pp,
                    const DelayedProof& proof,
                    std::string_view context) {
    // Recover w_j = z^(j+2) from the context and the two initial commitments.
    auto weights = bridge_weights(pp, proof.argument, context);
    return !weights.empty() && valid_point(proof.aggregate, pp) &&
           check(pp, {proof.aggregate, std::move(weights)}, false, proof.argument,
                 "delayed", context);
}

// The homomorphism proof uses the same weights in its additional equation.
// Recovering these coefficients alone does not verify the range argument.
ScalarVector delayed_weights(const PublicParameters& pp,
                             const DelayedProof& proof,
                             std::string_view context) {
    auto weights = bridge_weights(pp, proof.argument, context);
    if (weights.empty()) {
        throw std::invalid_argument("invalid bridge commitments");
    }
    return weights;
}

namespace detail {

PublicParameters setup_selection(const std::shared_ptr<ECGroup>& group,
                                 const std::shared_ptr<Zn>& ring,
                                 const ECPoint& g,
                                 const ECPoint& h,
                                 std::size_t range_bits,
                                 std::size_t count,
                                 bool positive) {
    if (!count || count > std::numeric_limits<std::size_t>::max() / 2) {
        throw std::invalid_argument("invalid aggregate Bulletproofs++ size");
    }
    return {count, bpp::setup(group, ring, g, h, range_bits, positive ? 2 * count : count)};
}

ProverState prepare(const PublicParameters& pp,
                    const ScalarVector& values,
                    bool positive,
                    Proof& proof) {
    if (!valid_dimensions(pp, positive) || values.size() != pp.value_count) {
        throw std::invalid_argument("invalid number of values in aggregate Bulletproofs++");
    }

    // Store the k original values first, followed by the k shifted values in the same order.
    ScalarVector blocks;
    blocks.reserve(pp.circuit.max_aggregation);
    for (const auto& v : values) {
        if (!valid_scalar(v, pp) || (positive && v.value.is_zero())) {
            throw std::invalid_argument("invalid aggregate Bulletproofs++ value");
        }
        blocks.push_back(v);
    }

    // Checking both v_j and v_j - 1 in [0, 2^range_bits) excludes zero
    // and keeps the same upper bound.
    if (positive) {
        const auto one = pp.circuit.ring_ctx->get_one();
        for (const auto& v : values) {
            blocks.push_back(v - one);
        }
    }
    auto digits = bpp::detail::prepare(pp.circuit, blocks, proof);
    return {std::move(blocks), std::move(digits)};
}

ScalarVector selection_weights(const PublicParameters& pp, bool positive,
                               const Proof& proof, std::ostringstream& transcript) {
    if (!valid_dimensions(pp, positive) || !valid_point(proof.c_l, pp) ||
        !valid_point(proof.c_o, pp)) {
        return {};
    }
    // The caller has already appended the index commitments.
    // Append the digit commitments before deriving the common weights 1, z, ..., z^(k-1).
    append_parameters(transcript, pp, "selection", {});
    transcript << proof.c_l << proof.c_o;
    const auto& ring = *pp.circuit.ring_ctx;
    const auto z = challenge(transcript, ring, "z");
    return powers(pp, z, ring.get_one());
}

void respond(const PublicParameters& pp,
             ProverState&& state,
             bool positive,
             const ScalarVector& weights,
             const ZnElement& randomness,
             Proof& proof,
             std::string_view context) {
    if (!valid_dimensions(pp, positive) || weights.size() != pp.value_count ||
        state.values.size() != pp.circuit.max_aggregation || !valid_scalar(randomness, pp) ||
        !std::all_of(state.values.begin(), state.values.end(),
                     [&](const ZnElement& v) { return valid_scalar(v, pp); }) ||
        !std::all_of(weights.begin(), weights.end(), [&](const ZnElement& w) {
            return valid_scalar(w, pp) && !w.value.is_zero();
        })) {
        throw std::invalid_argument("invalid selection opening");
    }
    // The verifier recovers V from the index polynomials. No extra point is sent.
    const auto v = commitment(pp, weights, state.values, randomness);
    finish(pp, {v, weights}, std::move(state), randomness, positive, proof, "selected", context);
}

bool verify_embedded(const PublicParameters& pp,
                     bool positive,
                     const Statement& statement,
                     const Proof& proof,
                     std::string_view context) {
    // Use the V recovered by the calling protocol in exactly the same transcript as in respond().
    return check(pp, statement, positive, proof, "selected", context);
}

} // namespace detail
} // namespace taihang::zkp::range_proofs::aggregate_bulletproof_plus_plus
