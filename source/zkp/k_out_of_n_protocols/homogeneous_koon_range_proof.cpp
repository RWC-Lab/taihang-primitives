/****************************************************************************
 * @file      homogeneous_koon_range_proof.cpp
 * @brief     Homogeneous k-out-of-n range proof.
 *****************************************************************************/

#include <taihang/zkp/k_out_of_n_protocols/homogeneous_koon_range_proof.hpp>

#include <algorithm>
#include <bit>
#include <locale>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>

#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

namespace taihang::zkp::koon::homogeneous_range {
namespace {

using nizk::multi_exponentiation::detail::ProofContext;
using nizk::multi_exponentiation::detail::folding_rounds;
using nizk::multi_exponentiation::detail::nonzero_challenge;
using nizk::multi_exponentiation::detail::powers;

namespace selection = homogeneous::detail;
namespace bpp = range_proofs::aggregate_bulletproof_plus_plus;
namespace range = range_proofs::aggregate_range;

// The selection equation and the range equation refer to the same Pedersen commitment.
// Both sets of parameters must use the same g and h.
bool compatible_range(const PublicParameters& pp) {
    const auto& sp = pp.subset;
    const auto& rp = pp.range;
    return rp.group_ctx == sp.group_ctx && rp.ring_ctx == sp.ring_ctx &&
           rp.g.group_ctx == sp.group_ctx.get() && rp.h.group_ctx == sp.group_ctx.get() &&
           rp.g.pt_ptr && rp.h.pt_ptr && rp.g == sp.g && rp.h == sp.h;
}

bool compatible_range(const BPPlusPlusParameters& pp) {
    const auto& sp = pp.subset;
    const auto& rp = pp.range.circuit;
    return rp.group_ctx == sp.group_ctx && rp.ring_ctx == sp.ring_ctx &&
           rp.max_aggregation == sp.threshold * (pp.interval == Interval::Positive ? 2 : 1) &&
           range_proofs::bulletproof_plus_plus::detail::valid_parameters(rp, rp.max_aggregation) &&
           rp.g == sp.g && rp.h == sp.h;
}

// The interval fixes how many decompositions are required for the k openings.
// Check it before using the dimensions of the embedded proof.
bool valid_parameters(const auto& pp) {
    const auto& sp = pp.subset;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    const auto generator = [&](const ECPoint& point) {
        return point.group_ctx == ctx.group && point.pt_ptr && !point.is_at_infinity();
    };
    return (pp.interval == Interval::Positive || pp.interval == Interval::Nonnegative) &&
           sp.group_ctx && sp.ring_ctx && sp.group_ctx->order == sp.ring_ctx->modulus &&
           sp.curve_id == sp.group_ctx->curve_id && sp.statement_count >= 2 &&
           std::has_single_bit(sp.statement_count) && sp.threshold > 0 &&
           sp.threshold <= sp.statement_count && pp.range.value_count == sp.threshold &&
           sp.index_bits == folding_rounds(sp.statement_count) &&
           sp.vector_g.size() == sp.statement_count && sp.vector_h.size() == sp.statement_count &&
           sp.index_g.size() == sp.threshold * sp.index_bits &&
           generator(sp.g) && generator(sp.h) && generator(sp.u) && generator(sp.inner_product_u) &&
           std::all_of(sp.index_g.begin(), sp.index_g.end(), generator) &&
           std::all_of(sp.vector_g.begin(), sp.vector_g.end(), generator) &&
           std::all_of(sp.vector_h.begin(), sp.vector_h.end(), generator) &&
           compatible_range(pp);
}

bool valid_statement(const homogeneous::PublicParameters& sp, const Statement& statement) {
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    return sp.group_ctx && sp.ring_ctx && statement.commitments.size() == sp.statement_count &&
           ctx.points(statement.commitments);
}

bool valid_selection(const homogeneous::PublicParameters& pp,
                     const homogeneous::SelectionProof& proof) {
    const ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    const auto& linear = proof.linear_binary;
    return ctx.point(proof.b) && ctx.point(proof.p) && ctx.scalar(proof.z_p) &&
           ctx.point(linear.a) && ctx.point(linear.c) && ctx.point(linear.d) &&
           ctx.scalar(linear.z_a) && ctx.scalar(linear.z_c) && ctx.scalars(linear.f) &&
           ctx.points(proof.c_c) && ctx.points(proof.c_p);
}

void check_inputs(const auto& pp, const Statement& statement, const Witness& witness) {
    const auto& sp = pp.subset;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    if (!valid_statement(sp, statement) || !ctx.scalars(witness.values) ||
        !ctx.scalars(witness.randomness)) {
        throw std::invalid_argument("invalid homogeneous range statement or witness");
    }
}

PublicParameters parameters(homogeneous::PublicParameters subset,
                            std::size_t range_bits,
                            Interval interval) {
    if (interval != Interval::Positive && interval != Interval::Nonnegative) {
        throw std::invalid_argument("unknown homogeneous range interval");
    }
    // Only the k selected values require bit decompositions.
    // Pad the inner-product vectors to the next power of two.
    auto range_pp = range::setup(subset.group_ctx, subset.ring_ctx, range_bits,
                                 subset.threshold, subset.g, subset.h, subset.inner_product_u);
    return {std::move(subset), std::move(range_pp), interval};
}

detail::Rounds first_round(const PublicParameters& pp,
                           const Statement& statement,
                           const Proof& proof,
                           std::string_view context,
                           std::ostringstream& transcript) {
    transcript << "taihang/homogeneous-koon-range/v1/";
    selection::append_first(transcript, pp.subset, statement, proof.subset, context);
    return detail::first_round(pp.range, proof.range, proof.shifted, transcript);
}

ZnElement final_round(const PublicParameters& pp,
                      const Proof& proof,
                      detail::Rounds& rounds,
                      std::ostringstream& transcript) {
    // In Figure 5 both lists of correction terms
    // and the polynomial commitments T1 and T2 precede the challenges x_1 and x_2.
    selection::append_corrections(transcript, proof.subset);
    detail::final_round(pp.range, proof.range, proof.shifted, rounds, transcript);
    return powers(pp.subset.index_bits + 1, rounds.selector_x).back().inv();
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t statement_count,
                       std::size_t threshold,
                       std::size_t range_bits,
                       Interval interval) {
    return parameters(homogeneous::setup(curve_id, statement_count, threshold),
                      range_bits, interval);
}

PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       const ECPoint& g,
                       const ECPoint& h,
                       std::size_t statement_count,
                       std::size_t threshold,
                       std::size_t range_bits,
                       Interval interval) {
    return parameters(homogeneous::setup(group_ctx, ring_ctx, g, h, statement_count, threshold),
                      range_bits, interval);
}

// The interval determines whether a second proof follows the argument
// for the unshifted values.
Proof initialize_proof(const PublicParameters& pp) {
    if (!valid_parameters(pp)) {
        throw std::invalid_argument("invalid homogeneous range parameters");
    }
    Proof proof{selection::initialize(pp.subset), range::initialize_proof(pp.range), std::nullopt};
    if (pp.interval == Interval::Positive) {
        proof.shifted = range::initialize_proof(pp.range);
    }
    return proof;
}

bool Proof::operator==(const Proof& other) const = default;

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    selection::write_commitments(os, proof.subset)
        << proof.subset.z_p << proof.subset.logarithmic_binary << proof.range;
    if (proof.shifted) {
        os << *proof.shifted;
    }
    return os;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    selection::read_commitments(is, proof.subset)
        >> proof.subset.z_p >> proof.subset.logarithmic_binary >> proof.range;
    if (is && proof.shifted) {
        is >> *proof.shifted;
    }
    return is;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    check_inputs(pp, statement, witness);
    Proof proof = initialize_proof(pp);
    auto state = selection::commit(pp.subset, statement, witness, proof.subset);
    auto masks = detail::prepare(pp.range, witness.values, proof.range, proof.shifted);

    // The index and bit commitments determine the common challenge z.
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    auto rounds = first_round(pp, statement, proof, context, transcript);

    // The random multiple of g hides the blinding factor.
    // Omitting the multiple of h preserves the value coefficient for the range equation.
    selection::correct(pp.subset, statement, rounds.weights, state, proof.subset, false);
    auto poly = detail::commit(pp.range, std::move(masks), rounds,
                               proof.range, proof.shifted);

    // The leading coefficient of each index polynomial contributes x_1^m.
    // Dividing z_g by this factor gives the blinding factor gamma in Figure 5.
    const ZnElement normalization = final_round(pp, proof, rounds, transcript);
    const ZnElement z_g = selection::respond(
        pp.subset, witness, std::move(state), rounds.weights, rounds.selector_x,
        proof.subset, transcript.str());
    transcript << proof.subset.linear_binary << proof.subset.z_p;
    detail::respond(pp.range, std::move(poly), rounds, z_g * normalization,
                    proof.range, proof.shifted, transcript.str());
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    if (!valid_parameters(pp) || !valid_statement(pp.subset, statement) ||
        !selection::valid(pp.subset, statement, proof.subset) ||
        !valid_selection(pp.subset, proof.subset) ||
        proof.shifted.has_value() != (pp.interval == Interval::Positive) ||
        !range::detail::valid_proof(pp.range, proof.range) ||
        (proof.shifted && !range::detail::valid_proof(pp.range, *proof.shifted))) {
        return false;
    }
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    auto rounds = first_round(pp, statement, proof, context, transcript);
    const ZnElement normalization = final_round(pp, proof, rounds, transcript);
    selection::Aggregate aggregate;
    if (!selection::verify_and_aggregate(pp.subset, statement, proof.subset, rounds.weights,
                                         rounds.selector_x, aggregate, transcript.str())) {
        return false;
    }

    // Scale the MSM by x_1^(-m).
    // The coefficient of h is now sum_i w_i*v_i and the coefficient of g is gamma.
    for (auto& scalar : aggregate.scalars) {
        scalar *= normalization;
    }
    transcript << proof.subset.linear_binary << proof.subset.z_p;
    return detail::verify(pp.range, rounds, aggregate.points, aggregate.scalars,
                          proof.range, proof.shifted, transcript.str());
}

namespace {

BPPlusPlusParameters bpp_parameters(homogeneous::PublicParameters subset,
                                   std::size_t bits, Interval interval) {
    if (interval != Interval::Positive && interval != Interval::Nonnegative) {
        throw std::invalid_argument("unknown homogeneous range interval");
    }
    auto params = bpp::detail::setup_selection(subset.group_ctx, subset.ring_ctx,
        subset.g, subset.h, bits, subset.threshold, interval == Interval::Positive);
    return {std::move(subset), std::move(params), interval};
}

// Use the index commitments and the first two Bulletproofs++ commitments to obtain
// one weight per selected index.
std::vector<ZnElement> selection_weights(const BPPlusPlusParameters& pp,
                                         const Statement& statement,
                                         const BPPlusPlusProof& proof,
                                         std::string_view context,
                                         std::ostringstream& transcript) {
    transcript.imbue(std::locale::classic());
    transcript << "taihang/homogeneous-koon-range/bp++/v1/";
    selection::append_first(transcript, pp.subset, statement, proof.subset, context);
    return bpp::detail::selection_weights(pp.range, pp.interval == Interval::Positive,
                                         proof.range, transcript);
}

ZnElement index_challenge(const BPPlusPlusParameters& pp, const BPPlusPlusProof& proof,
                          std::ostringstream& transcript) {
    // Both lists of correction terms are fixed before the evaluation of p_ij(X).
    selection::append_corrections(transcript, proof.subset);
    return range_proofs::norm_linear::detail::challenge(transcript, *pp.subset.ring_ctx, "x");
}

} // namespace

BPPlusPlusParameters setup_bp_plus_plus(int curve_id,
                                        std::size_t statement_count,
                                        std::size_t threshold,
                                        std::size_t range_bits,
                                        Interval interval) {
    return bpp_parameters(homogeneous::setup(curve_id, statement_count, threshold),
                         range_bits, interval);
}

BPPlusPlusParameters setup_bp_plus_plus(const std::shared_ptr<ECGroup>& group,
                                        const std::shared_ptr<Zn>& ring,
                                        const ECPoint& g,
                                        const ECPoint& h,
                                        std::size_t statement_count,
                                        std::size_t threshold,
                                        std::size_t range_bits,
                                        Interval interval) {
    return bpp_parameters(homogeneous::setup(group, ring, g, h, statement_count, threshold),
                         range_bits, interval);
}

BPPlusPlusProof initialize_proof(const BPPlusPlusParameters& pp) {
    if (!valid_parameters(pp)) {
        throw std::invalid_argument("invalid homogeneous range parameters");
    }
    return {selection::initialize(pp.subset), bpp::initialize_proof(pp.range)};
}

std::ostream& operator<<(std::ostream& os, const BPPlusPlusProof& proof) {
    return selection::write_commitments(os, proof.subset)
        << proof.subset.z_p << proof.subset.logarithmic_binary << proof.range;
}

std::istream& operator>>(std::istream& is, BPPlusPlusProof& proof) {
    return selection::read_commitments(is, proof.subset)
        >> proof.subset.z_p >> proof.subset.logarithmic_binary >> proof.range;
}

BPPlusPlusProof prove(const BPPlusPlusParameters& pp,
                      const Statement& statement,
                      const Witness& witness,
                      std::string_view context) {
    const auto& sp = pp.subset;
    check_inputs(pp, statement, witness);
    const bool positive = pp.interval == Interval::Positive;
    auto proof = initialize_proof(pp);
    auto indices = selection::commit(sp, statement, witness, proof.subset);
    auto digits = bpp::detail::prepare(pp.range, witness.values, positive, proof.range);

    // C_L contains both blocks for a positive interval. The weights now
    // depend on all digits and on the indices committed in B and P.
    std::ostringstream transcript;
    const auto weights = selection_weights(pp, statement, proof, context, transcript);
    if (weights.empty()) {
        throw std::invalid_argument("invalid homogeneous range parameters");
    }
    selection::correct(sp, statement, weights, indices, proof.subset, false);
    const auto x = index_challenge(pp, proof, transcript);
    const auto z_g = selection::respond(sp, witness, std::move(indices), weights, x,
                                        proof.subset, transcript.view());

    // The coefficient of X^m in the weighted sum selects the k values.
    // Dividing by x^m gives a commitment with blinding factor z_g/x^m.
    transcript << proof.subset.linear_binary << proof.subset.z_p << proof.subset.logarithmic_binary;
    const auto gamma = z_g * powers(sp.index_bits + 1, x).back().inv();
    bpp::detail::respond(pp.range, std::move(digits), positive, weights, gamma,
                        proof.range, transcript.view());
    return proof;
}

bool verify(const BPPlusPlusParameters& pp,
            const Statement& statement,
            const BPPlusPlusProof& proof,
            std::string_view context) {
    const auto& sp = pp.subset;
    if (!valid_parameters(pp) || !valid_statement(sp, statement) ||
        !selection::valid(sp, statement, proof.subset) ||
        !valid_selection(sp, proof.subset)) {
        return false;
    }
    std::ostringstream transcript;
    auto weights = selection_weights(pp, statement, proof, context, transcript);
    if (weights.empty()) {
        return false;
    }
    const auto x = index_challenge(pp, proof, transcript);
    selection::Aggregate aggregate;
    if (!selection::verify_and_aggregate(sp, statement, proof.subset, weights, x,
                                         aggregate, transcript.view())) {
        return false;
    }

    // Undo the leading factor x^m on every term of the selection equation before
    // evaluating the MSM for V.
    const auto normalization = powers(sp.index_bits + 1, x).back().inv();
    for (auto& a : aggregate.scalars) {
        a *= normalization;
    }
    auto v = ec_point_msm(aggregate.points, aggregate.scalars);

    // The range argument continues from the completed selection proof, including the proof
    // that the selected indices are distinct.
    transcript << proof.subset.linear_binary << proof.subset.z_p << proof.subset.logarithmic_binary;
    return bpp::detail::verify_embedded(pp.range, pp.interval == Interval::Positive,
        {std::move(v), std::move(weights)}, proof.range, transcript.view());
}

namespace detail {

namespace {

ZnElement next(std::ostringstream& transcript, const Zn& ring) {
    const ZnElement result = nonzero_challenge(transcript.str(), ring);
    transcript << result;
    return result;
}

} // namespace

// The k-out-of-n and 1-out-of-n protocols share these range rounds.
// The parent supplies the selection commitments and the normalized blinding factor.
Masks prepare(const range::PublicParameters& pp,
              const ScalarVector& values,
              range::Proof& proof,
              std::optional<range::Proof>& shifted) {
    Masks masks{range::detail::prepare(pp, values, proof), std::nullopt};

    // The first proof bounds v above. Requiring v-1 to lie in the same interval excludes v = 0.
    if (shifted) {
        ScalarVector decremented = values;
        for (auto& value : decremented) {
            value -= pp.ring_ctx->get_one();
        }
        masks.shifted = range::detail::prepare(pp, decremented, *shifted);
    }
    return masks;
}

Rounds first_round(const range::PublicParameters& pp,
                   const range::Proof& proof,
                   const std::optional<range::Proof>& shifted,
                   std::ostringstream& transcript) {
    // Commit to both bit decompositions before deriving the weights for the selected values.
    transcript << pp.range_bits << '/' << pp.value_count << '/'
               << (shifted ? "positive/" : "range/") << proof.a << proof.s;
    if (shifted) {
        transcript << shifted->a << shifted->s;
    }
    const auto& ring = *pp.ring_ctx;
    Rounds rounds;
    rounds.value.y = next(transcript, ring);
    rounds.value.z = next(transcript, ring);
    if (shifted) {
        rounds.shifted = Challenges{next(transcript, ring), next(transcript, ring),
                                    ring.get_zero()};
    }

    // The first z determines the weights w_i in both proofs.
    // Each inner-product polynomial uses its own y and z,
    // including its own factor z^2 on the aggregate commitment.
    rounds.weights = powers(pp.value_count, rounds.value.z);
    return rounds;
}

Polynomials commit(const range::PublicParameters& pp,
                   Masks&& masks,
                   const Rounds& rounds,
                   range::Proof& proof,
                   std::optional<range::Proof>& shifted) {
    const auto& c = rounds.value;
    Polynomials polynomials{range::detail::commit(
        pp, std::move(masks.value), rounds.weights, c.y, c.z, c.z * c.z, proof), std::nullopt};
    if (shifted) {
        const auto& d = *rounds.shifted;
        polynomials.shifted = range::detail::commit(
            pp, std::move(*masks.shifted), rounds.weights, d.y, d.z, d.z * d.z, *shifted);
    }
    return polynomials;
}

void final_round(const range::PublicParameters& pp,
                 const range::Proof& proof,
                 const std::optional<range::Proof>& shifted,
                 Rounds& rounds,
                 std::ostringstream& transcript) {
    transcript << proof.t1 << proof.t2;
    if (shifted) {
        transcript << shifted->t1 << shifted->t2;
    }

    // Derive x_1 for the index polynomials, followed by x_2 for the range polynomial.
    // A second range proof has its own evaluation challenge.
    rounds.selector_x = next(transcript, *pp.ring_ctx);
    rounds.value.x = next(transcript, *pp.ring_ctx);
    if (shifted) {
        rounds.shifted->x = next(transcript, *pp.ring_ctx);
    }
}

void respond(const range::PublicParameters& pp,
             Polynomials&& polynomials,
             const Rounds& rounds,
             const ZnElement& blinding,
             range::Proof& proof,
             std::optional<range::Proof>& shifted,
             std::string_view context) {
    // Both proofs use gamma. Separate their inner-product transcripts even though they have
    // the same selection responses as a prefix.
    const auto& c = rounds.value;
    range::detail::respond(pp, std::move(polynomials.value), blinding, c.y, c.z, c.x,
                           proof, std::string(context) + "/value");
    if (shifted) {
        const auto& d = *rounds.shifted;
        range::detail::respond(pp, std::move(*polynomials.shifted), blinding, d.y, d.z,
                               d.x, *shifted, std::string(context) + "/shifted");
    }
}

bool verify(const range::PublicParameters& pp,
            const Rounds& rounds,
            std::vector<const ECPoint*>& points,
            ScalarVector& scalars,
            const range::Proof& proof,
            const std::optional<range::Proof>& shifted,
            std::string_view context) {
    const auto& c = rounds.value;
    if (!range::detail::verify_embedded(pp, points, scalars, rounds.weights, c.y, c.z,
                                        c.x, proof, std::string(context) + "/value")) {
        return false;
    }
    if (!shifted) {
        return true;
    }

    // Subtracting h*sum_i w_i gives
    //
    //   V' = g*gamma + h*sum_i w_i*(v_i - 1).
    //
    // The shifted commitment has the same blinding factor gamma.
    ZnElement sum = pp.ring_ctx->get_zero();
    for (const auto& weight : rounds.weights) {
        sum += weight;
    }
    points.push_back(&pp.h);
    scalars.push_back(-sum);
    const auto& d = *rounds.shifted;
    return range::detail::verify_embedded(pp, points, scalars, rounds.weights, d.y, d.z,
                                          d.x, *shifted, std::string(context) + "/shifted");
}

} // namespace detail

} // namespace taihang::zkp::koon::homogeneous_range
