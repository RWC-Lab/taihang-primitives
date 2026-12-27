/****************************************************************************
 * @file      homogeneous_koon_range_proof.cpp
 * @brief     Homogeneous k-out-of-n range proof.
 *****************************************************************************/

#include <taihang/zkp/k_out_of_n_protocols/homogeneous_koon_range_proof.hpp>

#include <locale>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>

#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

namespace taihang::zkp::koon::homogeneous_range {
namespace {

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
           rp.g.group_ctx == sp.group_ctx.get() && rp.h.group_ctx == sp.group_ctx.get() &&
           rp.g.pt_ptr && rp.h.pt_ptr && rp.g == sp.g && rp.h == sp.h;
}

// The interval fixes how many decompositions are required for the k openings.
// Check it before using the dimensions of the embedded proof.
bool valid_parameters(const auto& pp) {
    const auto& sp = pp.subset;
    return (pp.interval == Interval::Positive || pp.interval == Interval::Nonnegative) &&
           selection::valid_parameters(sp) && pp.range.value_count == sp.threshold &&
           compatible_range(pp);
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

// Keep the encoded linear commitments only for this invocation. 
// Both range protocols bind the complete linear proof after the selection challenges.
struct SelectionTranscript {
    std::ostringstream stream;
    std::string linear_commitments;

    SelectionTranscript() {
        stream.imbue(std::locale::classic());
    }

    void append_responses(const homogeneous::SelectionProof& proof) {
        stream << linear_commitments;
        nizk::linear_binary_vector::detail::write_responses(stream, proof.linear_binary);
        stream << proof.z_p;
    }
};

detail::Rounds first_round(const PublicParameters& pp,
                           const Statement& statement,
                           const Proof& proof,
                           std::string_view context,
                           SelectionTranscript& transcript) {
    transcript.stream << "taihang/homogeneous-koon-range/v1/";
    selection::append_first(transcript.stream, pp.subset, statement, proof.subset, context,
                            &transcript.linear_commitments);
    return detail::first_round(pp.range, proof.range, proof.shifted, transcript.stream);
}

void final_round(const PublicParameters& pp,
                 const Proof& proof,
                 detail::Rounds& rounds,
                 std::ostringstream& transcript) {
    // In Figure 5 both lists of correction terms
    // and the polynomial commitments T1 and T2 
    // precede the challenges x_1 and x_2.
    selection::append_corrections(transcript, proof.subset);
    detail::final_round(pp.range, proof.range, proof.shifted, rounds, transcript);
}

// The selection transcript fixes G. 
// Both range arguments supply the coefficient of G in their final verification equation.
auto selection_terms(const homogeneous::PublicParameters& pp,
                     const Statement& statement,
                     const homogeneous::SelectionProof& proof,
                     const std::vector<ZnElement>& weights,
                     const std::vector<ZnElement>& x_power) {
    return [&](const ZnElement& scale, auto& points, auto& scalars) {
        return selection::verify_and_append(pp, statement, proof, weights, x_power,
                                            &scale, points, scalars);
    };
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

// The interval determines whether a second proof follows the argument for the unshifted values.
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
    Proof proof = initialize_proof(pp);
    auto state = selection::commit(pp.subset, statement, witness, proof.subset);
    auto masks = detail::prepare(pp.range, witness.values, proof.range, proof.shifted);

    // The index and bit commitments determine the common challenge z.
    SelectionTranscript transcript;
    auto rounds = first_round(pp, statement, proof, context, transcript);

    // The random multiple of g hides the blinding factor.
    // Omitting the multiple of h preserves the value coefficient for the range equation.
    selection::correct(pp.subset, statement, rounds.weights, state, proof.subset,
                       selection::Aggregation::Range);
    auto poly = detail::commit(pp.range, std::move(masks), rounds,
                               proof.range, proof.shifted);

    // The leading coefficient of each index polynomial contributes x_1^m.
    // Dividing z_g by this factor gives the blinding factor gamma in Figure 5.
    final_round(pp, proof, rounds, transcript.stream);
    const ZnElement gamma = selection::respond(
        pp.subset, witness, std::move(state), rounds.weights, rounds.selector_x,
        proof.subset, transcript.stream.view());
    transcript.append_responses(proof.subset);
    detail::respond(pp.range, std::move(poly), rounds, gamma,
                    proof.range, proof.shifted, transcript.stream.view());
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    if (!valid_parameters(pp) || !selection::valid(pp.subset, statement, proof.subset) ||
        proof.shifted.has_value() != (pp.interval == Interval::Positive) ||
        !range::detail::valid_proof(pp.range, proof.range) ||
        (proof.shifted && !range::detail::valid_proof(pp.range, *proof.shifted))) {
        return false;
    }
    SelectionTranscript transcript;
    auto rounds = first_round(pp, statement, proof, context, transcript);
    final_round(pp, proof, rounds, transcript.stream);
    if (!proof.shifted) {
        // A single range equation needs the terms of V only once. 
        // Include its batching factor in the k weights before evaluating Equation (8).
        if (!selection::verify_bits(pp.subset, proof.subset, rounds.selector_x,
                                    transcript.stream.view(), nullptr)) {
            return false;
        }
        transcript.append_responses(proof.subset);
        const auto x_power = powers(pp.subset.index_bits + 1, rounds.selector_x);
        const auto append = selection_terms(pp.subset, statement, proof.subset,
                                            rounds.weights, x_power);
        const auto& c = rounds.value;
        return range::detail::verify_selected(pp.range, append, rounds.weights, c.y, c.z, c.x,
            proof.range, transcript.stream.str() + "/value", &x_power.back());
    }

    // The positive interval has two independent range equations.
    // Check Equation (9) once and reuse the normalized coefficients in both.
    selection::Aggregate aggregate;
    if (!selection::verify_and_aggregate(
            pp.subset, statement, proof.subset, rounds.weights, rounds.selector_x,
            selection::Aggregation::Range, aggregate, transcript.stream.view())) {
        return false;
    }

    // Include the terms of V directly in the range verification equation.
    transcript.append_responses(proof.subset);
    return detail::verify(pp.range, rounds, aggregate.points, aggregate.scalars,
                          proof.range, proof.shifted, transcript.stream.view());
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

// Use the index commitments and the first two Bulletproofs++ commitments 
// to obtain one weight per selected index.
std::vector<ZnElement> selection_weights(const BPPlusPlusParameters& pp,
                                         const Statement& statement,
                                         const BPPlusPlusProof& proof,
                                         std::string_view context,
                                         SelectionTranscript& transcript,
                                         bpp::detail::FirstRound& first) {
    transcript.stream << "taihang/homogeneous-koon-range/bp++/v2/";
    selection::append_first(transcript.stream, pp.subset, statement, proof.subset, context,
                            &transcript.linear_commitments);
    return bpp::detail::selection_weights(pp.range, pp.interval == Interval::Positive,
                                          proof.range, transcript.stream, &first);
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
    const bool positive = pp.interval == Interval::Positive;
    if (!valid_parameters(pp)) {
        throw std::invalid_argument("invalid homogeneous range parameters");
    }
    // prepare() and respond() supply all circuit commitments and the norm proof.
    BPPlusPlusProof proof{selection::initialize(sp), bpp::Proof()};
    auto indices = selection::commit(sp, statement, witness, proof.subset);
    auto digits = bpp::detail::prepare(pp.range, witness.values, positive, proof.range);

    // C_L contains both blocks for a positive interval. 
    // The weights now depend on all digits and on the indices committed in B and P.
    SelectionTranscript transcript;
    bpp::detail::FirstRound first;
    const auto weights = selection_weights(pp, statement, proof, context, transcript, first);
    if (weights.empty()) {
        throw std::invalid_argument("invalid homogeneous range parameters");
    }
    selection::correct(sp, statement, weights, indices, proof.subset,
                       selection::Aggregation::Range);
    const auto x = index_challenge(pp, proof, transcript.stream);
    std::ostringstream binary;
    ZnElement divisor;
    const auto z_g = selection::respond(sp, witness, std::move(indices), weights, x,
        proof.subset, transcript.stream.view(), nullptr, &binary, &divisor);

    // The coefficient of X^m in the weighted sum selects the k values.
    // Invert x^m with the digit denominators to obtain the blinding factor z_g/x^m.
    transcript.append_responses(proof.subset);
    transcript.stream << binary.view();
    bpp::detail::respond_selected(pp.range, std::move(digits), positive, weights, z_g,
                                  proof.range, transcript.stream.view(), first, &divisor);
    return proof;
}

bool verify(const BPPlusPlusParameters& pp,
            const Statement& statement,
            const BPPlusPlusProof& proof,
            std::string_view context) {
    const auto& sp = pp.subset;
    if (!valid_parameters(pp) || !selection::valid(sp, statement, proof.subset)) {
        return false;
    }
    SelectionTranscript transcript;
    bpp::detail::FirstRound first;
    const auto weights = selection_weights(pp, statement, proof, context, transcript, first);
    if (weights.empty()) {
        return false;
    }
    const auto x = index_challenge(pp, proof, transcript.stream);
    std::ostringstream binary;
    if (!selection::verify_bits(sp, proof.subset, x, transcript.stream.view(), &binary)) {
        return false;
    }

    // All terms of G are fixed before alpha. 
    // For V = G/x^m, apply the coefficient of V divided by x^m to the k weights in Equation (8).
    // Equation (9) is checked separately with its original coefficients.
    transcript.append_responses(proof.subset);
    transcript.stream << binary.view();
    const auto x_power = powers(sp.index_bits + 1, x);
    const auto append = selection_terms(sp, statement, proof.subset, weights, x_power);
    return bpp::detail::verify_selected(pp.range, pp.interval == Interval::Positive,
        {x_power.back(), append}, weights, proof.range, transcript.stream.view(), first);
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
    // Both proofs use gamma. 
    // Separate their inner-product transcripts 
    // even though they have the same selection responses as a prefix.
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
    if (!range::detail::verify_selected(pp, points, scalars, rounds.weights, c.y, c.z,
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
    return range::detail::verify_selected(pp, points, scalars, rounds.weights, d.y, d.z,
                                          d.x, *shifted, std::string(context) + "/shifted");
}

} // namespace detail

} // namespace taihang::zkp::koon::homogeneous_range
