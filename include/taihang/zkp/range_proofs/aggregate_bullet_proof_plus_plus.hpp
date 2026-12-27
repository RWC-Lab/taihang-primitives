/****************************************************************************
 * @file      aggregate_bullet_proof_plus_plus.hpp
 * @brief     Bulletproofs++ range argument for an aggregate commitment.
 *
 * Given nonzero weights w_j and V = g*r + h*sum_j w_j*v_j, 
 * the prover knows an opening of V with all v_j in [0, 2^range_bits). 
 * In the value row of Bulletproofs++, digit t of v_j has coefficient w_j * 16^t.
 *
 * The opening of a public weighted sum need not be unique. 
 * In a proof of partial knowledge 
 * the prover first commits to the digits and indices or preimages. 
 * A common challenge then determines the weights in both arguments. 
 * The parent protocol checks the equation for V.
 *****************************************************************************/

#ifndef TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_AGGREGATE_BULLET_PROOF_PLUS_PLUS_HPP
#define TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_AGGREGATE_BULLET_PROOF_PLUS_PLUS_HPP

#include <cstddef>
#include <iosfwd>
#include <memory>
#include <string_view>
#include <vector>

#include <taihang/zkp/range_proofs/bullet_proof_plus_plus.hpp>

namespace taihang::zkp::range_proofs::aggregate_bulletproof_plus_plus {

/** @brief Public parameters for a range proof on one aggregate commitment. */
struct PublicParameters {
    // Number of terms in the weighted sum, before any shift.
    std::size_t value_count = 0;

    // One digit block for each v_j and, in a positive interval, one for each v_j - 1.
    bulletproof_plus_plus::PublicParameters circuit;
};

/** @brief Aggregate commitment V and the nonzero weights w_j in value order. */
struct Statement {
    ECPoint aggregate;
    std::vector<ZnElement> weights;
};

/** @brief Values v_j and the blinding factor r opening V. */
struct Witness {
    std::vector<ZnElement> values;
    // One scalar for V, equal to sum_j w_j*r_j for an aggregate of individual openings.
    ZnElement randomness;
};

/** @brief A public V requires only the four circuit commitments and the norm linear proof. */
using Proof = bulletproof_plus_plus::Proof;

/** @brief The delayed argument transmits a single additional point V. */
struct DelayedProof {
    ECPoint aggregate;
    Proof argument;

    bool operator==(const DelayedProof& other) const = default;
    friend std::ostream& operator<<(std::ostream& os, const DelayedProof& proof);
    /** @note Call initialize_delayed_proof() before reading. */
    friend std::istream& operator>>(std::istream& is, DelayedProof& proof);
};

/**
 * @brief Set up a P-256 range argument for an aggregate commitment.
 * @param curve_id OpenSSL identifier of P-256.
 * @param range_bits Bit width of each value, a multiple of four in [4, 64].
 * @param value_count Number of values, at least one.
 */
PublicParameters setup(int curve_id,
                       std::size_t range_bits,
                       std::size_t value_count);

/** @brief Use the Pedersen bases and arithmetic contexts of a parent protocol. */
PublicParameters setup(const std::shared_ptr<ECGroup>& group,
                       const std::shared_ptr<Zn>& ring,
                       const ECPoint& g,
                       const ECPoint& h,
                       std::size_t range_bits,
                       std::size_t value_count);

/** @brief Initialize the points and scalars for a proof of the prescribed dimensions. */
Proof initialize_proof(const PublicParameters& pp);

/** @brief Initialize the range proof and its additional aggregate commitment V. */
DelayedProof initialize_delayed_proof(const PublicParameters& pp);

/** @brief Prove the range of the values in an opening of V with the given weights. */
Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context = {});

/** @brief Check the opening against V, the ordered weights and the associated data. */
bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context = {});

/**
 * @brief Derive w_j = z^(j+2) after C_L and C_O and include V in the proof.
 *
 * The parent binds the preimage commitment in context. 
 * The prover sets
 *
 *   V = sum_j z^(j+2) * (g*r_j + h*v_j).
 *
 * The additional homomorphism equation uses the same weights and the same V.
 */
DelayedProof prove_delayed(const PublicParameters& pp,
                           const std::vector<ZnElement>& values,
                           const std::vector<ZnElement>& randomness,
                           std::string_view context = {});

/** @brief Check the delayed argument. The parent verifies the homomorphism equation. */
bool verify_delayed(const PublicParameters& pp,
                    const DelayedProof& proof,
                    std::string_view context = {});

/** @brief Recover the weights in public index order from C_L and C_O. */
std::vector<ZnElement> delayed_weights(const PublicParameters& pp,
                                       const DelayedProof& proof,
                                       std::string_view context = {});

namespace detail {

using ScalarVector = std::vector<ZnElement>;
using bulletproof_plus_plus::detail::FirstRound;
using bulletproof_plus_plus::detail::Selection;

/** @brief Private openings fixed before deriving the selection weights. */
struct ProverState {
    // All v_j in column order, followed by all v_j - 1 for a positive interval.
    ScalarVector values;
    bulletproof_plus_plus::detail::ProverState digits;
};

/** @brief Reserve a second block for the shifted values in a positive interval. */
PublicParameters setup_selection(const std::shared_ptr<ECGroup>& group,
                                 const std::shared_ptr<Zn>& ring,
                                 const ECPoint& g,
                                 const ECPoint& h,
                                 std::size_t range_bits,
                                 std::size_t count,
                                 bool positive);

/** @brief Commit to v and, for a positive interval, v - 1 in the same C_L. */
ProverState prepare(const PublicParameters& pp,
                    const ScalarVector& values,
                    bool positive,
                    Proof& proof);

/**
 * @brief Append C_L and C_O after the index commitments and derive 1,z,...,z^(k-1).
 * @param first If supplied, retain the four encodings for this selection only.
 * @return An empty vector for incompatible parameters or first-round commitments.
 */
ScalarVector selection_weights(const PublicParameters& pp, bool positive,
                               const Proof& proof, std::ostringstream& transcript,
                               FirstRound* first = nullptr);

/** @brief Open the selected aggregate after the index polynomial challenge. */
void respond(const PublicParameters& pp,
             ProverState&& state,
             bool positive,
             const ScalarVector& weights,
             const ZnElement& randomness,
             Proof& proof,
             std::string_view context,
             const FirstRound* first = nullptr);

/** @brief Verify V and, when required, V - h*sum_j w_j with one norm linear argument. */
bool verify_embedded(const PublicParameters& pp,
                     bool positive,
                     const Statement& statement,
                     const Proof& proof,
                     std::string_view context,
                     const FirstRound* first = nullptr);

/**
 * @brief Open the aggregate selected by the index polynomials with randomness z_g/x^m.
 * @param divisor If supplied, randomness is z_g and divisor is x^m.
 * @pre The complete selection transcript in context determines V before alpha.
 *      Use the weights and the first round of the same selection.
 */
void respond_selected(const PublicParameters& pp,
                      ProverState&& state,
                      bool positive,
                      const ScalarVector& weights,
                      const ZnElement& randomness,
                      Proof& proof,
                      std::string_view context,
                      const FirstRound& first,
                      const ZnElement* divisor = nullptr);

/**
 * @brief Substitute V = G / x^m in the norm verification equation.
 * @pre The parent checks the input points and fixes G and x in the selection transcript.
 *      The selection equation must hold independently of the range proof.
 */
bool verify_selected(const PublicParameters& pp,
                     bool positive,
                     const Selection& selection,
                     const ScalarVector& weights,
                     const Proof& proof,
                     std::string_view context,
                     const FirstRound& first);

/** @brief Use the checked points and coefficients of an already expanded G. */
bool verify_selected(const PublicParameters& pp,
                     bool positive,
                     const std::vector<const ECPoint*>& points,
                     const ScalarVector& scalars,
                     const ScalarVector& weights,
                     const Proof& proof,
                     std::string_view context,
                     const FirstRound& first,
                     const ZnElement* divisor = nullptr);

} // namespace detail
} // namespace taihang::zkp::range_proofs::aggregate_bulletproof_plus_plus

#endif // TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_AGGREGATE_BULLET_PROOF_PLUS_PLUS_HPP
