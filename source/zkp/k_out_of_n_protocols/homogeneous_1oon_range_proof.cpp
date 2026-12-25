/****************************************************************************
 * @file      homogeneous_1oon_range_proof.cpp
 * @brief     Homogeneous 1-out-of-n range proof.
 *****************************************************************************/

#include <taihang/zkp/k_out_of_n_protocols/homogeneous_1oon_range_proof.hpp>

#include <algorithm>
#include <locale>
#include <memory>
#include <sstream>
#include <string>
#include <utility>

#include <taihang/zkp/k_out_of_n_protocols/groth_kohlweiss_proof.hpp>
#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

namespace taihang::zkp::koon::homogeneous_1oon_range {
namespace {

using nizk::multi_exponentiation::detail::ProofContext;
using nizk::multi_exponentiation::detail::commit_vector;
using nizk::multi_exponentiation::detail::derive_generator;
using nizk::multi_exponentiation::detail::powers;
using nizk::multi_exponentiation::detail::require;

namespace selector = groth_kohlweiss::detail;
namespace binary = nizk::fixed_weight_binary_vector;
namespace linear = nizk::linear_binary_vector;
namespace selected_range = homogeneous_range::detail;
namespace range = range_proofs::aggregate_range;
namespace bpp = range_proofs::aggregate_bulletproof_plus_plus;
using ScalarVector = std::vector<ZnElement>;

SelectorParameters setup_selector(int curve_id, std::size_t statement_count) {
    auto group = std::make_shared<ECGroup>(curve_id);
    auto ring = std::make_shared<Zn>(group->order);
    const auto h = derive_generator("taihang/one-hot/base-h", *group);
    return binary::setup_selector(group, ring, group->get_generator(), h, statement_count);
}

// The public selector S has n coordinates.
// The auxiliary commitment B only needs the m bits of the selected index.
linear::PublicParameters setup_index(const SelectorParameters& sp) {
    require(binary::detail::valid_selector(sp), "invalid one-hot selector parameters");
    std::vector<ECPoint> bases;
    bases.reserve(sp.rounds);
    for (std::size_t i = 0; i < sp.rounds; ++i) {
        bases.push_back(derive_generator(
            "taihang/homogeneous-1oon/index/" + std::to_string(i), *sp.group_ctx));
    }
    return linear::setup(sp.group_ctx, sp.ring_ctx, sp.u, bases);
}

bool valid_range(const PublicParameters& pp) {
    const auto& rp = pp.range;
    const ProofContext ctx{pp.selector.group_ctx.get(), pp.selector.ring_ctx.get()};
    return rp.group_ctx == pp.selector.group_ctx && rp.ring_ctx == pp.selector.ring_ctx &&
           ctx.point(rp.g) && ctx.point(rp.h) && rp.g == pp.selector.g && rp.h == pp.selector.h;
}

bool valid_range(const BPPlusPlusParameters& pp) {
    const auto& rp = pp.range.circuit;
    return rp.group_ctx == pp.selector.group_ctx && rp.ring_ctx == pp.selector.ring_ctx &&
           rp.max_aggregation == (pp.interval == Interval::Positive ? 2u : 1u) &&
           range_proofs::bulletproof_plus_plus::detail::valid_parameters(rp, rp.max_aggregation) &&
           rp.g == pp.selector.g && rp.h == pp.selector.h;
}

bool valid_parameters(const auto& pp) {
    const auto& sp = pp.selector;
    const auto& index = pp.index;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    return sp.group_ctx && sp.ring_ctx && binary::detail::valid_selector(sp) &&
           pp.range.value_count == 1 &&
           (pp.interval == Interval::Nonnegative || pp.interval == Interval::Positive) &&
           index.group_ctx == sp.group_ctx && index.ring_ctx == sp.ring_ctx &&
           index.vector_length == sp.rounds && index.vector_g.size() == sp.rounds &&
           ctx.point(index.h) && index.h == sp.u && ctx.points(index.vector_g) &&
           valid_range(pp);
}

bool valid_statement(const auto& pp, const Statement& statement) {
    const auto& sp = pp.selector;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    return statement.commitments.size() == sp.vector_length &&
           ctx.point(statement.selector.s) && ctx.points(statement.commitments);
}

// Both range arguments use the same public statement and index commitments.
// The caller supplies the domain and appends the range commitments.
void append_index(const SelectorParameters& sp, const Statement& statement,
                  const auto& proof, std::string_view context, std::ostringstream& transcript) {
    transcript << sp.curve_id << '/'
               << sp.vector_length << '/' << context.size() << '/' << context
               << sp.g << sp.h << sp.u << statement.selector.s;
    for (const auto& commitment : statement.commitments) {
        transcript << commitment;
    }
    transcript << proof.linear_binary.a << proof.b
               << proof.linear_binary.c << proof.linear_binary.d;

    // For k = 1 the only weight is one.
    // Figure 8 therefore allows the prover to compute both lists of correction terms
    // before deriving the range challenges.
    for (const auto& point : proof.c_c) {
        transcript << point;
    }
    for (const auto& point : proof.c_s) {
        transcript << point;
    }
}

std::ostream& write_index(std::ostream& os, const auto& proof) {
    os << proof.b << proof.linear_binary;
    for (const auto& point : proof.c_c) {
        os << point;
    }
    for (const auto& point : proof.c_s) {
        os << point;
    }
    return os << proof.z_s << proof.range;
}

std::istream& read_index(std::istream& is, auto& proof) {
    is >> proof.b >> proof.linear_binary;
    for (auto& point : proof.c_c) {
        if (!(is >> point)) {
            return is;
        }
    }
    for (auto& point : proof.c_s) {
        if (!(is >> point)) {
            return is;
        }
    }
    return is >> proof.z_s >> proof.range;
}

// Keep the openings of B, C_c and C_s until the range protocol supplies x.
struct IndexState {
    linear::Witness index;
    linear::detail::ProverState bits;
    ScalarVector rho;
    ScalarVector beta;
};

IndexState commit_index(const auto& pp, const Statement& statement,
                        const Witness& witness, auto& proof) {
    const auto& sp = pp.selector;
    const std::size_t n = sp.vector_length;
    const std::size_t m = sp.rounds;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    require(valid_statement(pp, statement) && witness.opening.index < n &&
            ctx.scalar(witness.randomness) && ctx.scalar(witness.value) &&
            ctx.scalar(witness.opening.randomness),
            "invalid homogeneous 1oon statement or index");
    const auto zero = sp.ring_ctx->get_zero();
    const auto one = sp.ring_ctx->get_one();

    // Commit to the m bits of the index in little-endian order.
    // Exactly one public index has this binary representation.
    linear::Witness index{ScalarVector(m, zero), sp.ring_ctx->gen_random()};
    for (std::size_t bit = 0; bit < m; ++bit) {
        index.a[bit] = (witness.opening.index >> bit) & 1U ? one : zero;
    }
    auto state = linear::detail::commit(pp.index, index);
    proof.b = commit_vector(pp.index.vector_g, sp.u, index.a, index.r);
    proof.linear_binary.a = state.a;
    proof.linear_binary.c = state.c;
    proof.linear_binary.d = state.d;

    // The coefficient of X^m in p_j(X) is one at the committed index and zero elsewhere.
    // The two lists of correction terms use the same lower coefficients.
    const auto coefficients = selector::selector_coefficients(index.a, state.alpha);
    std::vector<ECPoint> bases;
    bases.reserve(n);

    // S commits to s on G and to s - 1^n on H.
    // Hence a lower coefficient of p_j multiplies G_j + H_j.
    for (std::size_t j = 0; j < n; ++j) {
        bases.push_back(sp.vector_g[j] + sp.vector_h[j]);
    }

    // The two equations use independent blinding factors and the same p_j(X).
    auto rho = gen_random_znelement_vector(sp.ring_ctx, m);
    auto beta = gen_random_znelement_vector(sp.ring_ctx, m);
    for (std::size_t d = 0; d < m; ++d) {
        proof.c_c[d] = commit_vector(statement.commitments, sp.g, coefficients[d], rho[d]);
        proof.c_s[d] = commit_vector(bases, sp.u, coefficients[d], beta[d]);
    }
    return {std::move(index), std::move(state), std::move(rho), std::move(beta)};
}

ZnElement respond_index(const auto& pp, const Witness& witness, IndexState&& state,
                        const ZnElement& x, auto& proof, std::ostringstream& transcript,
                        ZnElement* divisor = nullptr) {
    const auto m = pp.selector.rounds;
    const auto x_power = powers(m + 1, x);
    proof.linear_binary = linear::detail::respond(pp.index, state.index, std::move(state.bits), x);

    // Subtract the C_c terms from the weighted sum and add the C_s terms to x^m*S.
    // The prover sends z_s and uses z_g/x^m as the blinding factor in the range proof.
    ZnElement z_g = witness.randomness * x_power.back();
    proof.z_s = witness.opening.randomness * x_power.back();
    for (std::size_t d = 0; d < m; ++d) {
        z_g -= state.rho[d] * x_power[d];
        proof.z_s += state.beta[d] * x_power[d];
    }
    transcript << proof.linear_binary << proof.z_s;
    if (divisor) {
        *divisor = x_power.back();
        return z_g;
    }
    return z_g * x_power.back().inv();
}

bool valid_index(const auto& pp, const Statement& statement, const auto& proof) {
    const auto& sp = pp.selector;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    const auto& bits = proof.linear_binary;
    return valid_parameters(pp) && valid_statement(pp, statement) && bits.f.size() == sp.rounds &&
           proof.c_c.size() == sp.rounds && proof.c_s.size() == sp.rounds &&
           ctx.scalar(proof.z_s) && ctx.scalar(bits.z_a) && ctx.scalar(bits.z_c) &&
           ctx.scalars(bits.f) && ctx.point(proof.b) && ctx.point(bits.a) &&
           ctx.point(bits.c) && ctx.point(bits.d) && ctx.points(proof.c_c) && ctx.points(proof.c_s);
}

bool verify_index(const auto& pp, const Statement& statement, const auto& proof,
                  const ZnElement& x, std::vector<const ECPoint*>& points,
                  ScalarVector& scalars, std::ostringstream& transcript,
                  ZnElement* divisor = nullptr) {
    const auto& sp = pp.selector;
    const std::size_t n = sp.vector_length;
    const std::size_t m = sp.rounds;

    // Check the bit responses at the same x used below to evaluate every p_j.
    if (!linear::detail::verify_with_challenge(pp.index, {proof.b}, proof.linear_binary, x)) {
        return false;
    }

    // The verification equation for S in Figure 8 is
    //
    //   x^m*S - sum_j (G_j*p_j(x) + H_j*(p_j(x) - x^m))
    //         + sum_d C_s[d]*x^d = u*z_s.
    const auto x_power = powers(m + 1, x);
    std::vector<const ECPoint*> link{&statement.selector.s, &sp.u};
    ScalarVector link_scalars{x_power.back(), -proof.z_s};
    link.reserve(2 * n + m + 2);
    link_scalars.reserve(2 * n + m + 2);
    points.reserve(n + m);

    // Check the opening of S and use the same p_j(x) for the terms of V
    // in the range verification equation.
    scalars = selector::selector_weights(proof.linear_binary.f, x);
    scalars.reserve(n + m);
    for (std::size_t j = 0; j < n; ++j) {
        const auto& value = scalars[j];
        link.push_back(&sp.vector_g[j]);
        link.push_back(&sp.vector_h[j]);
        link_scalars.push_back(-value);
        link_scalars.push_back(x_power.back() - value);
        points.push_back(&statement.commitments[j]);
    }
    for (std::size_t d = 0; d < m; ++d) {
        link.push_back(&proof.c_s[d]);
        link_scalars.push_back(x_power[d]);
        points.push_back(&proof.c_c[d]);
        scalars.push_back(-x_power[d]);
    }
    if (!ec_point_msm(link, link_scalars).is_at_infinity()) {
        return false;
    }

    // Dividing sum_j p_j(x)*C_j - sum_d x^d*C_c[d] by x^m gives a
    // commitment to the selected value with blinding factor z_g/x^m.
    // Bulletproofs++ includes x^m in its batch inversion.
    if (divisor) {
        *divisor = x_power.back();
    } else {
        const auto scale = x_power.back().inv();
        for (auto& scalar : scalars) {
            scalar *= scale;
        }
    }
    transcript << proof.linear_binary << proof.z_s;
    return true;
}

ScalarVector selection_weights(const BPPlusPlusParameters& pp, const Statement& statement,
                               const BPPlusPlusProof& proof, std::string_view context,
                               std::ostringstream& transcript, bpp::detail::FirstRound& first) {
    transcript.imbue(std::locale::classic());
    transcript << "taihang/homogeneous-1oon-range/bp++/v2/";
    append_index(pp.selector, statement, proof, context, transcript);
    return bpp::detail::selection_weights(pp.range, pp.interval == Interval::Positive,
                                         proof.range, transcript, &first);
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t statement_count,
                       std::size_t range_bits,
                       Interval interval) {
    return setup(setup_selector(curve_id, statement_count), range_bits, interval);
}

PublicParameters setup(const SelectorParameters& sp,
                       std::size_t range_bits,
                       Interval interval) {
    require(interval == Interval::Nonnegative || interval == Interval::Positive,
            "unknown homogeneous range interval");
    return {sp, setup_index(sp),
            range::setup(sp.group_ctx, sp.ring_ctx, range_bits, 1, sp.g, sp.h,
                         sp.inner_product_u), interval};
}

Proof initialize_proof(const PublicParameters& pp) {
    require(valid_parameters(pp), "invalid homogeneous 1oon range parameters");
    const ECPoint point(pp.selector.group_ctx);
    const ZnElement scalar(pp.selector.ring_ctx);
    const std::vector<ECPoint> corrections(pp.selector.rounds, point);
    Proof proof{point, linear::initialize_proof(pp.index), corrections, corrections,
                scalar, range::initialize_proof(pp.range), std::nullopt};

    // Only a positive interval carries a second Bulletproof for v - 1.
    // The interval in the public parameters fixes the layout when reading.
    if (pp.interval == Interval::Positive) {
        proof.shifted = range::initialize_proof(pp.range);
    }
    return proof;
}

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    write_index(os, proof);
    if (proof.shifted) {
        os << *proof.shifted;
    }
    return os;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    if (read_index(is, proof) && proof.shifted) {
        is >> *proof.shifted;
    }
    return is;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    auto proof = initialize_proof(pp);
    auto index = commit_index(pp, statement, witness, proof);
    auto masks = selected_range::prepare(pp.range, {witness.value}, proof.range, proof.shifted);

    // Use one transcript up to the evaluation challenges.
    // The selector response then supplies the opening for the range proof.
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << "taihang/homogeneous-1oon-range/v1/";
    append_index(pp.selector, statement, proof, context, transcript);
    auto rounds = selected_range::first_round(pp.range, proof.range, proof.shifted, transcript);
    auto poly = selected_range::commit(pp.range, std::move(masks), rounds,
                                       proof.range, proof.shifted);
    selected_range::final_round(pp.range, proof.range, proof.shifted, rounds, transcript);
    const auto gamma = respond_index(pp, witness, std::move(index), rounds.selector_x,
                                     proof, transcript);
    selected_range::respond(pp.range, std::move(poly), rounds, gamma,
                            proof.range, proof.shifted, transcript.view());
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    if (!valid_index(pp, statement, proof) ||
        proof.shifted.has_value() != (pp.interval == Interval::Positive) ||
        !range::detail::valid_proof(pp.range, proof.range) ||
        (proof.shifted && !range::detail::valid_proof(pp.range, *proof.shifted))) {
        return false;
    }
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << "taihang/homogeneous-1oon-range/v1/";
    append_index(pp.selector, statement, proof, context, transcript);
    auto rounds = selected_range::first_round(pp.range, proof.range, proof.shifted, transcript);
    selected_range::final_round(pp.range, proof.range, proof.shifted, rounds, transcript);
    std::vector<const ECPoint*> points;
    ScalarVector scalars;

    // Pass the bases and scalars of the recovered commitment directly to the range verifier.
    return verify_index(pp, statement, proof, rounds.selector_x, points, scalars, transcript) &&
           selected_range::verify(pp.range, rounds, points, scalars, proof.range,
                                  proof.shifted, transcript.view());
}

BPPlusPlusParameters setup_bp_plus_plus(int curve_id,
                                        std::size_t statement_count,
                                        std::size_t range_bits,
                                        Interval interval) {
    return setup_bp_plus_plus(setup_selector(curve_id, statement_count), range_bits, interval);
}

BPPlusPlusParameters setup_bp_plus_plus(const SelectorParameters& sp,
                                        std::size_t range_bits,
                                        Interval interval) {
    require(interval == Interval::Nonnegative || interval == Interval::Positive,
            "unknown homogeneous range interval");
    return {sp, setup_index(sp),
            bpp::detail::setup_selection(sp.group_ctx, sp.ring_ctx, sp.g, sp.h,
                                        range_bits, 1, interval == Interval::Positive), interval};
}

BPPlusPlusProof initialize_proof(const BPPlusPlusParameters& pp) {
    require(valid_parameters(pp), "invalid homogeneous 1oon range parameters");
    const ECPoint point(pp.selector.group_ctx);
    const std::vector<ECPoint> corrections(pp.selector.rounds, point);
    return {point, linear::initialize_proof(pp.index), corrections, corrections,
            ZnElement(pp.selector.ring_ctx), bpp::initialize_proof(pp.range)};
}

std::ostream& operator<<(std::ostream& os, const BPPlusPlusProof& proof) {
    return write_index(os, proof);
}

std::istream& operator>>(std::istream& is, BPPlusPlusProof& proof) {
    return read_index(is, proof);
}

BPPlusPlusProof prove(const BPPlusPlusParameters& pp,
                      const Statement& statement,
                      const Witness& witness,
                      std::string_view context) {
    auto proof = initialize_proof(pp);
    auto index = commit_index(pp, statement, witness, proof);
    const bool positive = pp.interval == Interval::Positive;

    // For a positive interval put v and v - 1 in the same Bulletproofs++ argument.
    auto digits = bpp::detail::prepare(pp.range, {witness.value}, positive, proof.range);

    // Fix C_L, C_O and both lists of correction terms before deriving x.
    std::ostringstream transcript;
    bpp::detail::FirstRound first;
    const auto weights = selection_weights(pp, statement, proof, context, transcript, first);
    require(!weights.empty(), "invalid homogeneous range parameters");
    const auto x = range_proofs::norm_linear::detail::challenge(
        transcript, *pp.selector.ring_ctx, "x");
    ZnElement divisor;
    const auto z_g = respond_index(pp, witness, std::move(index), x, proof, transcript, &divisor);
    bpp::detail::respond_selected(pp.range, std::move(digits), positive, weights, z_g,
                                  proof.range, transcript.view(), first, &divisor);
    return proof;
}

bool verify(const BPPlusPlusParameters& pp,
            const Statement& statement,
            const BPPlusPlusProof& proof,
            std::string_view context) {
    if (!valid_index(pp, statement, proof)) {
        return false;
    }
    std::ostringstream transcript;
    bpp::detail::FirstRound first;
    const auto weights = selection_weights(pp, statement, proof, context, transcript, first);
    if (weights.empty()) {
        return false;
    }
    const auto x = range_proofs::norm_linear::detail::challenge(
        transcript, *pp.selector.ring_ctx, "x");
    std::vector<const ECPoint*> points;
    ScalarVector scalars;
    ZnElement divisor;
    if (!verify_index(pp, statement, proof, x, points, scalars, transcript, &divisor)) {
        return false;
    }

    // Include the terms of G/x^m directly in the norm equation.
    return bpp::detail::verify_selected(pp.range, pp.interval == Interval::Positive,
        points, scalars, weights, proof.range, transcript.view(), first, &divisor);
}

} // namespace taihang::zkp::koon::homogeneous_1oon_range
