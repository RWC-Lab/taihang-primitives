/****************************************************************************
 * @file      heterogeneous_1oon_range_proof.cpp
 * @brief     Heterogeneous 1-out-of-n range proof.
 *****************************************************************************/

#include <taihang/zkp/k_out_of_n_protocols/heterogeneous_1oon_range_proof.hpp>

#include <algorithm>
#include <locale>
#include <memory>
#include <sstream>
#include <string>
#include <type_traits>
#include <utility>

#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

namespace taihang::zkp::koon::heterogeneous_1oon_range {
namespace {

using nizk::multi_exponentiation::detail::ProofContext;
using nizk::multi_exponentiation::detail::commit_vector;
using nizk::multi_exponentiation::detail::derive_generator;
using nizk::multi_exponentiation::detail::nonzero_challenge;
using nizk::multi_exponentiation::detail::powers;
using nizk::multi_exponentiation::detail::require;

namespace binary = nizk::fixed_weight_binary_vector;
namespace representation = nizk::multi_exponentiation;
namespace evaluation = nizk::homomorphism_evaluation;
namespace range = range_proofs::aggregate_range;
namespace bpp = range_proofs::bulletproof_plus_plus;
using ScalarVector = std::vector<ZnElement>;

bool single_value(const range::PublicParameters& pp) {
    return pp.value_count == 1;
}

bool single_value(const bpp::PublicParameters& pp) {
    return pp.max_aggregation == 1 && bpp::detail::valid_parameters(pp, 1);
}

bool valid_parameters(const auto& pp) {
    const auto& sp = pp.selector;
    const auto& cp = pp.commitment;
    const auto& consistency = pp.consistency;
    const auto& rp = pp.range;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    if (!sp.group_ctx || !sp.ring_ctx || !binary::detail::valid_selector(sp) ||
        pp.range_coordinate >= 2 ||
        cp.group_ctx != sp.group_ctx || cp.ring_ctx != sp.ring_ctx ||
        consistency.group_ctx != sp.group_ctx || consistency.ring_ctx != sp.ring_ctx ||
        rp.group_ctx != sp.group_ctx || rp.ring_ctx != sp.ring_ctx || !single_value(rp)) {
        return false;
    }

    // P contains n bits, 2n preimage coordinates and n blinding factors.
    // Replacing G by H in its first n bases gives the basis for P - S.
    const auto n = sp.vector_length;
    const auto base = [&](const ECPoint& p) {
        return p.group_ctx == ctx.group && p.pt_ptr && !p.is_at_infinity();
    };
    return cp.vector_length == 4 * n && cp.vector_g.size() == 4 * n &&
           cp.rounds == sp.rounds + 2 && consistency.rounds == cp.rounds &&
           consistency.vector_length == cp.vector_length && consistency.g.size() == 4 * n &&
           std::all_of(cp.vector_g.begin(), cp.vector_g.end(), base) &&
           std::all_of(consistency.g.begin(), consistency.g.end(), base) &&
           std::equal(sp.vector_g.begin(), sp.vector_g.end(), cp.vector_g.begin()) &&
           std::equal(sp.vector_h.begin(), sp.vector_h.end(), consistency.g.begin()) &&
           std::equal(cp.vector_g.data() + n, cp.vector_g.data() + 4 * n,
                      consistency.g.data() + n) &&
           base(cp.u) && cp.u == sp.u && base(rp.g) && base(rp.h) &&
           rp.g == sp.g && rp.h == sp.h;
}

bool valid_statement(const auto& pp, const Statement& statement) {
    const auto& sp = pp.selector;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    const auto valid_row = [&](const auto& row) {
        return std::all_of(row.begin(), row.end(), [&](const ECPoint& p) {
            return ctx.point(p);
        });
    };
    return valid_parameters(pp) && statement.bases.size() == sp.vector_length &&
           statement.outputs.size() == sp.vector_length && ctx.point(statement.selector.s) &&
           std::all_of(statement.bases.begin(), statement.bases.end(), valid_row) &&
           std::all_of(statement.outputs.begin(), statement.outputs.end(), valid_row);
}

// The bounded coordinate is part of the statement. 
// Keep the order of the two rows of each map and their images when deriving the common context.
std::string binding_context(const auto& pp,
                            const Statement& statement,
                            const auto& proof,
                            std::string_view context) {
    const auto& sp = pp.selector;
    std::ostringstream out;
    out.imbue(std::locale::classic());
    if constexpr (std::is_same_v<std::decay_t<decltype(pp)>, BPPlusPlusParameters>) {
        out << "taihang/heterogeneous-1oon-range/bp++/v1/";
    } else {
        out << "taihang/heterogeneous-1oon-range/v1/";
    }
    out << sp.curve_id << '/'
        << sp.vector_length << '/' << pp.range.range_bits << '/' << pp.range_coordinate
        << '/' << context.size() << '/' << context << sp.g << sp.h << sp.u
        << statement.selector.s << proof.p << proof.v;
    for (std::size_t j = 0; j < sp.vector_length; ++j) {
        for (const auto& base : statement.bases[j]) {
            out << base;
        }
        out << statement.outputs[j][0] << statement.outputs[j][1];
    }
    return out.str();
}

// For each j the two output equations give F_j(w_j) - s_j*Y_j = 0.
// The additional equation h*w_j[c] + g*r_j - s_j*V = 0 uses the same V for every j
// because exactly one s_j is one.
evaluation::Statement relation(const auto& pp,
                               const Statement& statement,
                               const auto& proof,
                               const std::string& context) {
    const auto& sp = pp.selector;
    const std::size_t n = sp.vector_length;

    // For zero-based j, weight the two outputs by rho^(3j) and rho^(3j+1)
    // and the equation for V by rho^(3j+2).
    const auto rho = powers(3 * n, nonzero_challenge(context, *sp.ring_ctx));
    evaluation::Statement result{proof.p, sp.group_ctx->get_infinity(),
                                 std::vector<ECPoint>(4 * n, ECPoint(sp.group_ctx))};
    for (std::size_t j = 0; j < n; ++j) {
        const auto& bases = statement.bases[j];
        const auto& outputs = statement.outputs[j];
        const auto& a = rho[3 * j];
        const auto& b = rho[3 * j + 1];
        const auto& c = rho[3 * j + 2];

        // Collect the coefficient of s_j first. 
        // The following two columns multiply the preimage coordinates and the last block multiplies r_j.
        result.bases[j] = ec_point_msm({outputs[0], outputs[1], proof.v}, {-a, -b, -c});
        for (std::size_t coordinate = 0; coordinate < 2; ++coordinate) {
            auto& base = result.bases[n + 2 * j + coordinate];
            base = ec_point_msm(bases[coordinate], a, bases[2 + coordinate], b);

            // The opening of V contributes to just one of the two columns of F_j.
            if (coordinate == pp.range_coordinate) {
                base = base + sp.h * c;
            }
        }
        result.bases[3 * n + j] = sp.g * c;
    }
    return result;
}

representation::Statement consistency_target(const auto& pp,
                                              const Statement& statement,
                                              const auto& proof,
                                              const ZnElement& e) {
    const auto& sp = pp.selector;

    // The G coefficients cancel in P - S.
    // Subtracting u*f removes the blinding factor from A_x + e*(P - S).
    return {ec_point_msm({proof.p, statement.selector.s, proof.a_x, sp.u},
                         {e, -e, sp.ring_ctx->get_one(), -proof.f})};
}

SelectorParameters make_selector(int curve_id, std::size_t statement_count) {
    auto group = std::make_shared<ECGroup>(curve_id);
    auto ring = std::make_shared<Zn>(group->order);
    const auto h = derive_generator("taihang/one-hot/base-h", *group);
    return binary::setup_selector(
        group, ring, group->get_generator(), h, statement_count);
}

template <typename Parameters>
Parameters parameters(const SelectorParameters& selector,
                      std::size_t range_bits, std::size_t range_coordinate) {
    require(range_coordinate < 2, "invalid 1oon range coordinate");
    require(binary::detail::valid_selector(selector), "invalid one-hot selector parameters");
    const auto& sp = selector;

    // S uses G for s and H for s - 1^n.
    // The representation of P - S uses H for the first n coordinates
    // and retains the remaining 3*n bases of P.
    std::vector<ECPoint> bases = sp.vector_g;
    bases.reserve(4 * sp.vector_length);
    for (std::size_t i = 0; i < 3 * sp.vector_length; ++i) {
        bases.push_back(derive_generator(
            "taihang/heterogeneous-1oon/opening/" + std::to_string(i), *sp.group_ctx));
    }
    auto commitment = evaluation::setup(sp.group_ctx, sp.ring_ctx, sp.u, bases);
    std::copy(sp.vector_h.begin(), sp.vector_h.end(), bases.begin());
    auto consistency = representation::setup(sp.group_ctx, sp.ring_ctx, bases);

    // Both range arguments use the same Pedersen bases as V.
    // Only the chosen coordinate is decomposed.
    if constexpr (std::is_same_v<Parameters, BPPlusPlusParameters>) {
        return {sp, range_coordinate, std::move(commitment), std::move(consistency),
                bpp::setup(sp.group_ctx, sp.ring_ctx, sp.g, sp.h, range_bits, 1)};
    } else {
        return {sp, range_coordinate, std::move(commitment), std::move(consistency),
                range::setup(sp.group_ctx, sp.ring_ctx, range_bits, 1, sp.g, sp.h,
                             sp.inner_product_u)};
    }
}

template <typename Result>
Result initialize(const auto& pp, auto range_proof) {
    const auto& sp = pp.selector;
    const ECPoint point(sp.group_ctx);
    return {point, point, point, ZnElement(sp.ring_ctx),
            binary::initialize_proof(sp), representation::initialize_proof(pp.consistency),
            evaluation::initialize_proof(pp.commitment),
            std::move(range_proof)};
}

template <typename Result>
Result prove_preimage(const auto& pp,
                      const Statement& statement,
                      const Witness& witness,
                      std::string_view context) {
    const auto& sp = pp.selector;
    const std::size_t index = witness.opening.index;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    require(valid_statement(pp, statement) && index < sp.vector_length &&
            ctx.scalar(witness.opening.randomness) && ctx.scalar(witness.preimage[0]) &&
            ctx.scalar(witness.preimage[1]),
            "invalid heterogeneous 1oon statement or index");
    const std::size_t n = sp.vector_length;
    const auto& ring = sp.ring_ctx;
    const auto one = ring->get_one();
    const auto r_p = ring->gen_random();
    const auto r_v = ring->gen_random();

    // The two vectors in S are s and s - 1^n.
    // In particular, the selected entry of the second vector is zero.
    ScalarVector selection(n, ring->get_zero());
    ScalarVector complement(n, -one);
    selection[index] = one;
    complement[index] = ring->get_zero();

    // In y = (s, w_0, ..., w_{n-1}, r), each w_j contains two scalars.
    // Only w_l and r_l contain the supplied preimage and the blinding factor of V.
    ScalarVector y(4 * n, ring->get_zero());
    y[index] = one;
    y[n + 2 * index] = witness.preimage[0];
    y[n + 2 * index + 1] = witness.preimage[1];
    y[3 * n + index] = r_v;

    Result proof;

    // Use one commitment V for the selected preimage.
    // The other blocks of y are zero and contribute nothing to the three equations.
    const auto& value = witness.preimage[pp.range_coordinate];
    proof.v = ec_point_msm(sp.g, r_v, sp.h, value);
    proof.p = commit_vector(pp.commitment.vector_g, sp.u, y, r_p);

    // Bind S, P, V, and all homomorphisms and images
    // before deriving the coefficients of the aggregate homomorphism.
    // The range proof opens one value with weight one.
    const auto binding = binding_context(pp, statement, proof, context);
    if constexpr (std::is_same_v<std::decay_t<decltype(pp)>, BPPlusPlusParameters>) {
        proof.range = bpp::prove(pp.range, {{proof.v}}, {{r_v}, {value}}, binding + "/range");
    } else {
        proof.range = range::prove(pp.range, {proof.v, {one}}, {{value}, r_v}, binding + "/range");
    }
    // Prove that S selects exactly one position before relating its opening to P.
    proof.binary = binary::prove(sp, {statement.selector.s, 1},
        {selection, complement, witness.opening.randomness}, binding + "/selector");

    // The first n coordinates in the representation of P - S are 1 - s_j.
    // Mask this vector before applying the multi-exponentiation argument.
    auto response = gen_random_znelement_vector(ring, 4 * n);
    const auto beta = ring->gen_random();
    proof.a_x = commit_vector(pp.consistency.g, sp.u, response, beta);
    std::ostringstream input;
    input.imbue(std::locale::classic());
    input << binding << "/consistency" << proof.a_x;
    const auto e = nonzero_challenge(input.str(), *ring);
    proof.f = beta + e * (r_p - witness.opening.randomness);

    // The response on H uses 1 - s, since the H component of S is subtracted.
    // The other 3n coordinates come directly from y.
    for (std::size_t i = 0; i < response.size(); ++i) {
        response[i] += e * (i < n ? one - selection[i] : y[i]);
    }
    proof.representation = representation::prove(
        pp.consistency, consistency_target(pp, statement, proof, e),
        {std::move(response)}, input.str());

    // Prove the two output equations and the opening of V on the same commitment P.
    const auto maps = relation(pp, statement, proof, binding);
    proof.homomorphism = evaluation::prove(
        pp.commitment, maps, {std::move(y), r_p}, binding + "/evaluation");
    return proof;
}

bool verify_preimage(const auto& pp, const Statement& statement,
                     const auto& proof, std::string_view context) {
    const auto& sp = pp.selector;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    if (!valid_statement(pp, statement) || !ctx.point(proof.p) || !ctx.point(proof.v) ||
        !ctx.point(proof.a_x) || !ctx.scalar(proof.f)) {
        return false;
    }

    // Check the range of the value in V under the same public maps and coordinate 
    // as the consistency and evaluation proofs.
    const auto binding = binding_context(pp, statement, proof, context);
    if constexpr (std::is_same_v<std::decay_t<decltype(pp)>, BPPlusPlusParameters>) {
        if (!bpp::verify(pp.range, {{proof.v}}, proof.range, binding + "/range")) {
            return false;
        }
    } else if (!range::verify(pp.range, {proof.v, {sp.ring_ctx->get_one()}},
                              proof.range, binding + "/range")) {
        return false;
    }
    if (!binary::verify(sp, {statement.selector.s, 1}, proof.binary, binding + "/selector")) {
        return false;
    }

    // The indication bit vector has weight one. 
    // The proof on P - S ties the index in S to the preimage in P.
    // The homomorphism proof binds V to the designated coordinate of that preimage.
    std::ostringstream input;
    input.imbue(std::locale::classic());
    input << binding << "/consistency" << proof.a_x;
    const auto e = nonzero_challenge(input.str(), *sp.ring_ctx);
    if (!representation::verify(pp.consistency, consistency_target(pp, statement, proof, e),
                                proof.representation, input.str())) {
        return false;
    }
    return evaluation::verify(pp.commitment, relation(pp, statement, proof, binding),
                              proof.homomorphism, binding + "/evaluation");
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t statement_count,
                       std::size_t range_bits,
                       std::size_t range_coordinate) {
    return setup(make_selector(curve_id, statement_count), range_bits, range_coordinate);
}

PublicParameters setup(const SelectorParameters& selector,
                       std::size_t range_bits,
                       std::size_t range_coordinate) {
    return parameters<PublicParameters>(selector, range_bits, range_coordinate);
}

Proof initialize_proof(const PublicParameters& pp) {
    require(valid_parameters(pp), "invalid heterogeneous 1oon range parameters");
    return initialize<Proof>(pp, range::initialize_proof(pp.range));
}

// The public dimensions determine the lengths of the three auxiliary proofs
// and the final range proof.
std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    return os << proof.p << proof.v << proof.a_x << proof.f << proof.binary
              << proof.representation << proof.homomorphism << proof.range;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    return is >> proof.p >> proof.v >> proof.a_x >> proof.f >> proof.binary
              >> proof.representation >> proof.homomorphism >> proof.range;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    return prove_preimage<Proof>(pp, statement, witness, context);
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    return verify_preimage(pp, statement, proof, context);
}

BPPlusPlusParameters setup_bp_plus_plus(int curve_id,
                                        std::size_t statement_count,
                                        std::size_t range_bits,
                                        std::size_t range_coordinate) {
    return setup_bp_plus_plus(
        make_selector(curve_id, statement_count), range_bits, range_coordinate);
}

// The solvency proof supplies the selector parameters here 
// so that its two components use the same G, H and u in S.
BPPlusPlusParameters setup_bp_plus_plus(const SelectorParameters& selector,
                                        std::size_t range_bits,
                                        std::size_t range_coordinate) {
    return parameters<BPPlusPlusParameters>(selector, range_bits, range_coordinate);
}

BPPlusPlusProof initialize_proof(const BPPlusPlusParameters& pp) {
    require(valid_parameters(pp), "invalid heterogeneous 1oon range parameters");
    return initialize<BPPlusPlusProof>(pp, bpp::initialize_proof(pp.range, 1));
}

std::ostream& operator<<(std::ostream& os, const BPPlusPlusProof& proof) {
    return os << proof.p << proof.v << proof.a_x << proof.f << proof.binary
              << proof.representation << proof.homomorphism << proof.range;
}

std::istream& operator>>(std::istream& is, BPPlusPlusProof& proof) {
    return is >> proof.p >> proof.v >> proof.a_x >> proof.f >> proof.binary
              >> proof.representation >> proof.homomorphism >> proof.range;
}

BPPlusPlusProof prove(const BPPlusPlusParameters& pp,
                      const Statement& statement,
                      const Witness& witness,
                      std::string_view context) {
    return prove_preimage<BPPlusPlusProof>(pp, statement, witness, context);
}

bool verify(const BPPlusPlusParameters& pp,
            const Statement& statement,
            const BPPlusPlusProof& proof,
            std::string_view context) {
    return verify_preimage(pp, statement, proof, context);
}

} // namespace taihang::zkp::koon::heterogeneous_1oon_range
