/****************************************************************************
 * @file      heterogeneous_koon_range_proof.cpp
 * @brief     Heterogeneous k-out-of-n range proof.
 *****************************************************************************/

#include <taihang/zkp/k_out_of_n_protocols/heterogeneous_koon_range_proof.hpp>

#include <algorithm>
#include <istream>
#include <limits>
#include <locale>
#include <ostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>

#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

namespace taihang::zkp::koon::heterogeneous_range {
namespace {

using nizk::multi_exponentiation::detail::ProofContext;
using nizk::multi_exponentiation::detail::require;

namespace range = range_proofs::aggregate_range;
namespace bpp = range_proofs::aggregate_bulletproof_plus_plus;

bool compatible_range(const PublicParameters& pp) {
    const auto& sp = pp.core.selection;
    const auto& rp = pp.range;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    return rp.vector_g.size() == rp.vector_length && rp.vector_h.size() == rp.vector_length &&
           rp.group_ctx == sp.group_ctx && rp.ring_ctx == sp.ring_ctx &&
           ctx.point(rp.g) && ctx.point(rp.h) && ctx.point(rp.u) &&
           rp.g == sp.g && rp.h == sp.h && rp.u == sp.u;
}

bool compatible_range(const BPPlusPlusParameters& pp) {
    const auto& sp = pp.core.selection;
    const auto& rp = pp.range.circuit;
    return rp.max_aggregation == pp.core.statement_count &&
           rp.group_ctx == sp.group_ctx && rp.ring_ctx == sp.ring_ctx &&
           range_proofs::bulletproof_plus_plus::detail::valid_parameters(rp, rp.max_aggregation) &&
           rp.g == sp.g && rp.h == sp.h;
}

// The range proof has one slot per public statement, including unselected positions.
// The opening has one extra coordinate for the blinding factor.
bool compatible_parameters(const auto& pp) {
    const auto& core = pp.core;
    const auto& sp = core.selection;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    const auto base = [&](const ECPoint& p) { return p.group_ctx == ctx.group && p.pt_ptr; };
    return sp.group_ctx && sp.ring_ctx && heterogeneous::detail::valid_parameters(core) &&
           core.opening_length >= 2 &&
           pp.range_coordinate < core.opening_length - 1 &&
           pp.range.value_count == core.statement_count &&
           sp.group_ctx->order == sp.ring_ctx->modulus && base(sp.g) && base(sp.h) &&
           base(sp.u) && base(sp.inner_product_u) && base(core.commitment.u) &&
           std::all_of(sp.vector_g.begin(), sp.vector_g.end(), base) &&
           std::all_of(sp.vector_h.begin(), sp.vector_h.end(), base) &&
           std::all_of(core.commitment.vector_g.begin(), core.commitment.vector_g.end(), base) &&
           core.commitment.u == sp.u &&
           std::equal(sp.vector_g.begin(), sp.vector_g.end(), core.commitment.vector_g.begin()) &&
           compatible_range(pp);
}

/**
 * Append an identity point to each row of F_j.
 * The additional input r_j then leaves F_j(x_j) unchanged.
 */
bool extend_statement(const auto& pp,
                      const Statement& statement,
                      Statement& result) {
    if (!compatible_parameters(pp) || statement.bases.size() != pp.core.statement_count ||
        statement.outputs.size() != pp.core.statement_count) {
        return false;
    }
    const auto& sp = pp.core.selection;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    const auto columns = pp.core.opening_length - 1;
    const auto rows = pp.core.output_length;

    // Validate the supplied rows before allocating the extended matrices.
    for (std::size_t j = 0; j < pp.core.statement_count; ++j) {
        if (statement.bases[j].size() != columns * rows || statement.outputs[j].size() != rows ||
            !ctx.points(statement.bases[j]) || !ctx.points(statement.outputs[j])) {
            return false;
        }
    }
    result.outputs = statement.outputs;
    result.bases.reserve(pp.core.statement_count);
    const auto zero = sp.group_ctx->get_infinity();

    // The bases of each F_j are stored by row. 
    // Append the zero column inside each row so that
    // the second and subsequent rows retain their original inputs.
    for (const auto& matrix : statement.bases) {
        auto& extended = result.bases.emplace_back();
        extended.reserve(pp.core.opening_length * rows);
        for (std::size_t q = 0; q < rows; ++q) {
            const auto* row = matrix.data() + q * columns;
            extended.insert(extended.end(), row, row + columns);
            extended.push_back(zero);
        }
    }
    return heterogeneous::detail::valid_statement(pp.core, result);
}

std::string range_context(const auto& pp,
                          const Statement& statement,
                          const ECPoint& p,
                          const ECPoint& s,
                          std::string_view context) {
    // The range transcript includes the bounded coordinate, the ordered statement,
    // and the commitments P and S.
    const auto binding = heterogeneous::detail::binding_context(pp.core, statement, p, s, context);
    if constexpr (std::is_same_v<std::decay_t<decltype(pp)>, BPPlusPlusParameters>) {
        return binding + "/range/bp++/v1/" + std::to_string(pp.range_coordinate);
    }
    return binding + "/range/" + std::to_string(pp.range_coordinate);
}

// Bind the aggregate commitment and the powers of z from the range proof to the homomorphism proof.
std::string evaluation_context(const auto& proof, std::string_view context) {
    std::ostringstream out;
    out.imbue(std::locale::classic());
    out << context << "/bridge/" << proof;
    return out.str();
}

std::vector<ECPoint> bridge_bases(const auto& pp,
                                  const std::vector<ZnElement>& weights) {
    // Only the columns for v_j and r_j contribute to the additional equation
    //
    //   <bases, y> = sum_j w_j * (h*v_j + g*r_j).
    //
    // The first n columns correspond to s and therefore have identity bases.
    std::vector<ECPoint> bases(pp.core.commitment.vector_length,
        pp.core.selection.group_ctx->get_infinity());
    for (std::size_t j = 0; j < pp.core.statement_count; ++j) {
        const std::size_t index = pp.core.statement_count + j * pp.core.opening_length;
        bases[index + pp.range_coordinate] = pp.core.selection.h * weights[j];
        bases[index + pp.core.opening_length - 1] = pp.core.selection.g * weights[j];
    }
    return bases;
}

heterogeneous::PublicParameters setup_core(int curve_id, std::size_t statement_count,
                                          std::size_t threshold, std::size_t opening_length,
                                          std::size_t output_length, std::size_t range_coordinate) {
    require(opening_length > 0 && opening_length < std::numeric_limits<std::size_t>::max(),
            "heterogeneous range invalid opening length");

    // The designated coordinate must belong to the original preimage.
    // The appended coordinate is reserved for r_j.
    if (range_coordinate >= opening_length) {
        throw std::invalid_argument("heterogeneous range coordinate out of bounds");
    }
    return heterogeneous::setup(curve_id, statement_count, threshold, opening_length + 1,
                                output_length);
}

// Recreate the extended statement used to derive z.
// These coefficients can be recovered independently of the homomorphism verification.
std::vector<ZnElement> bridge_weights(const auto& pp, const Statement& statement,
                                      const auto& proof, std::string_view context) {
    Statement extended;
    if (!extend_statement(pp, statement, extended)) {
        throw std::invalid_argument("heterogeneous range statement dimensions mismatch");
    }
    const auto& sp = pp.core.selection;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    require(ctx.point(proof.core.p) && ctx.point(proof.core.s),
            "invalid heterogeneous range commitments");
    const auto binding = range_context(pp, extended, proof.core.p, proof.core.s, context);
    return delayed_weights(pp.range, proof.range, binding);
}

template <typename Result>
Result prove_preimages(const auto& pp, const Statement& statement,
                       const Witness& witness, std::string_view context) {
    Statement extended;
    if (!extend_statement(pp, statement, extended)) {
        throw std::invalid_argument("heterogeneous range statement dimensions mismatch");
    }
    require(witness.indices.size() == pp.core.threshold &&
            witness.openings.size() == pp.core.threshold,
            "heterogeneous range witness length mismatch");
    require(witness.randomness.size() == pp.core.threshold,
            "heterogeneous range randomness length mismatch");

    // Append r_j to the selected preimage. Only the bridge equation uses r_j.
    const auto& sp = pp.core.selection;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    require(ctx.scalars(witness.randomness), "invalid heterogeneous range blinding factor");
    heterogeneous::Witness augmented{witness.indices, {}};
    augmented.openings.reserve(pp.core.threshold);
    for (std::size_t i = 0; i < pp.core.threshold; ++i) {
        const auto& opening = witness.openings[i];
        require(opening.size() == pp.core.opening_length - 1 && ctx.scalars(opening),
                "invalid heterogeneous range opening");
        auto& row = augmented.openings.emplace_back();
        row.reserve(pp.core.opening_length);
        row.insert(row.end(), opening.begin(), opening.end());
        row.push_back(witness.randomness[i]);
    }

    // Expand the k openings to n blocks before forming P and S.
    // An unselected block contributes zero to both the value and the blinding factor.
    const auto state = heterogeneous::detail::prepare(pp.core, augmented);

    // Use the coordinates of y committed in P.
    // The exponent j+2 of z depends on the index of F_j in the statement,
    // independently of the order in which the witness supplies the preimages.
    const auto zero = pp.core.selection.ring_ctx->get_zero();
    std::vector<ZnElement> values(pp.core.statement_count, zero);
    std::vector<ZnElement> randomness(pp.core.statement_count, zero);
    for (std::size_t j = 0; j < pp.core.statement_count; ++j) {
        const std::size_t offset = pp.core.statement_count + j * pp.core.opening_length;
        values[j] = state.y[offset + pp.range_coordinate];
        randomness[j] = state.y[offset + pp.core.opening_length - 1];
    }
    Result proof;

    // The verifier in Figure 7 receives the individual bridge commitments V_j.
    // Here the commitments to the decompositions determine z,
    // and the prover computes V = sum_j z^(j+2)*V_j directly from the openings.
    const auto binding = range_context(pp, extended, state.p, state.s, context);
    proof.range = prove_delayed(pp.range, values, randomness, binding);
    const auto weights = delayed_weights(pp.range, proof.range, binding);
    const auto bases = bridge_bases(pp, weights);

    // The additional homomorphism on P binds V to the same preimages.
    proof.core = heterogeneous::detail::prove_prepared(
        pp.core, extended, state, evaluation_context(proof.range, binding),
        &bases, &proof.range.aggregate);
    return proof;
}

bool verify_preimages(const auto& pp, const Statement& statement,
                      const auto& proof, std::string_view context) {
    Statement extended;
    const auto& sp = pp.core.selection;
    const ProofContext ctx{sp.group_ctx.get(), sp.ring_ctx.get()};
    if (!ctx.point(proof.core.p) || !ctx.point(proof.core.s) ||
        !ctx.point(proof.core.a_x) || !ctx.scalar(proof.core.f) ||
        !extend_statement(pp, statement, extended)) {
        return false;
    }

    // Verify the aggregate range argument first,
    // using the same extended maps and preimage commitments as the prover.
    const auto binding = range_context(pp, extended, proof.core.p, proof.core.s, context);
    if (!verify_delayed(pp.range, proof.range, binding)) {
        return false;
    }

    // Recover the powers of z before checking the additional equation on P.
    // The range equation alone does not establish this correspondence.
    const auto weights = delayed_weights(pp.range, proof.range, binding);
    const auto bases = bridge_bases(pp, weights);
    return heterogeneous::detail::verify_extended(
        pp.core, extended, proof.core, evaluation_context(proof.range, binding),
        &bases, &proof.range.aggregate);
}

} // namespace

PublicParameters setup(int curve_id,
                       std::size_t statement_count,
                       std::size_t threshold,
                       std::size_t opening_length,
                       std::size_t output_length,
                       std::size_t range_bits,
                       std::size_t range_coordinate) {
    auto core = setup_core(curve_id, statement_count, threshold, opening_length,
                           output_length, range_coordinate);
    const auto& sp = core.selection;
    auto params = range::setup(sp.group_ctx, sp.ring_ctx, range_bits, statement_count,
                               sp.g, sp.h, sp.u);
    return {std::move(core), std::move(params), range_coordinate};
}

Proof initialize_proof(const PublicParameters& pp) {
    require(compatible_parameters(pp), "invalid heterogeneous range parameters");
    auto core = heterogeneous::initialize_proof(pp.core);
    core.evaluations.push_back(nizk::homomorphism_evaluation::initialize_proof(pp.core.commitment));
    return {std::move(core), range::initialize_delayed_proof(pp.range)};
}

bool Proof::operator==(const Proof& other) const {
    return core == other.core && range == other.range;
}

// The single delayed aggregate V is encoded with the range argument.
// The verifier derives its n coefficients from the transcript.
std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    return os << proof.core << proof.range;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    is >> proof.core;
    if (is) {
        is >> proof.range;
    }
    return is;
}

std::vector<ZnElement> aggregate_weights(const PublicParameters& pp,
                                         const Statement& statement,
                                         const Proof& proof,
                                         std::string_view context) {
    return bridge_weights(pp, statement, proof, context);
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    return prove_preimages<Proof>(pp, statement, witness, context);
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    return verify_preimages(pp, statement, proof, context);
}

BPPlusPlusParameters setup_bp_plus_plus(int curve_id,
                                        std::size_t statement_count,
                                        std::size_t threshold,
                                        std::size_t opening_length,
                                        std::size_t output_length,
                                        std::size_t range_bits,
                                        std::size_t range_coordinate) {
    auto core = setup_core(curve_id, statement_count, threshold, opening_length,
                           output_length, range_coordinate);
    const auto& sp = core.selection;
    auto params = bpp::setup(sp.group_ctx, sp.ring_ctx, sp.g, sp.h, range_bits, statement_count);
    return {std::move(core), std::move(params), range_coordinate};
}

BPPlusPlusProof initialize_proof(const BPPlusPlusParameters& pp) {
    require(compatible_parameters(pp), "invalid heterogeneous range parameters");
    auto core = heterogeneous::initialize_proof(pp.core);
    // Allocate the last evaluation for V in addition to the original output rows.
    // Its opening has the same length as the opening of P.
    core.evaluations.push_back(nizk::homomorphism_evaluation::initialize_proof(pp.core.commitment));
    return {std::move(core), bpp::initialize_delayed_proof(pp.range)};
}

std::ostream& operator<<(std::ostream& os, const BPPlusPlusProof& proof) {
    return os << proof.core << proof.range;
}

std::istream& operator>>(std::istream& is, BPPlusPlusProof& proof) {
    is >> proof.core;
    if (is) {
        is >> proof.range;
    }
    return is;
}

std::vector<ZnElement> aggregate_weights(const BPPlusPlusParameters& pp,
                                         const Statement& statement,
                                         const BPPlusPlusProof& proof,
                                         std::string_view context) {
    return bridge_weights(pp, statement, proof, context);
}

BPPlusPlusProof prove(const BPPlusPlusParameters& pp,
                      const Statement& statement,
                      const Witness& witness,
                      std::string_view context) {
    return prove_preimages<BPPlusPlusProof>(pp, statement, witness, context);
}

bool verify(const BPPlusPlusParameters& pp,
            const Statement& statement,
            const BPPlusPlusProof& proof,
            std::string_view context) {
    return verify_preimages(pp, statement, proof, context);
}

} // namespace taihang::zkp::koon::heterogeneous_range
