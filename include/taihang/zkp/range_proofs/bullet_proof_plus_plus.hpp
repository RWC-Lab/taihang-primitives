/****************************************************************************
 * @file      bullet_proof_plus_plus.hpp
 * @brief     Aggregated Bulletproofs++ range argument.
 *
 * For Pedersen commitments V_i = g*r_i + h*v_i, the prover demonstrates
 * that each v_i lies in [0, 2^range_bits). The reciprocal argument checks
 * membership of the base-16 digits in {0, ..., 15}. All values share one
 * vector of multiplicities and one weighted norm linear argument.
 *
 * The construction follows Section 6.4 of Bulletproofs++ and the batched
 * protocol in Section 5 of Notes on BulletProofs++ Range Proofs. In the
 * notation of the latter, h is G and g is H_0.
 *****************************************************************************/

#ifndef TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_BULLET_PROOF_PLUS_PLUS_HPP
#define TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_BULLET_PROOF_PLUS_PLUS_HPP

#include <cstddef>
#include <iosfwd>
#include <memory>
#include <string_view>
#include <vector>

#include <taihang/zkp/range_proofs/norm_linear_proof.hpp>

namespace taihang::zkp::range_proofs::bulletproof_plus_plus {

/** @brief Pedersen bases and generator capacity for aggregated range proofs. */
struct PublicParameters {
    int curve_id;
    std::size_t range_bits;
    std::size_t max_aggregation;
    std::shared_ptr<ECGroup> group_ctx;
    std::shared_ptr<Zn> ring_ctx;
    ECPoint g; ///< Blinding base of V_i.
    ECPoint h; ///< Value base of V_i.
    norm_linear::PublicParameters norm;
};

/** @brief One commitment V_i per value, in transcript order. */
struct Statement {
    std::vector<ECPoint> commitments;
};

/** @brief Blinding factors and values opening the commitments in the statement. */
struct Witness {
    std::vector<ZnElement> randomness;
    std::vector<ZnElement> values;
};

/** @brief Circuit commitments and the argument for the opening of C(tau). */
struct Proof {
    ECPoint c_l; ///< Base-16 digits.
    ECPoint c_o; ///< Multiplicities of the nonzero digits.
    ECPoint c_r; ///< Reciprocals of alpha plus each digit.
    ECPoint c_s; ///< Masks and blinding factors for the error terms.
    norm_linear::Proof norm;

    bool operator==(const Proof& other) const = default;

    friend std::ostream& operator<<(std::ostream& os, const Proof& proof);
    /** @note Initialize the proof with the actual number of commitments first. */
    friend std::istream& operator>>(std::istream& is, Proof& proof);
};

/**
 * @brief Set up a P-256 range proof with deterministic generators.
 * @param range_bits Bit width of each value, a multiple of four in [4, 64].
 * @param max_aggregation Maximum number of commitments in a statement.
 */
PublicParameters setup(int curve_id, std::size_t range_bits, std::size_t max_aggregation);

/**
 * @brief Use the caller's P-256 group, scalar ring and Pedersen bases.
 *
 * The caller supplies independently generated bases with no known
 * discrete logarithm relations to the other generators. Keep the public
 * parameters fixed after setup.
 */
PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       const ECPoint& g, const ECPoint& h,
                       std::size_t range_bits, std::size_t max_aggregation);

/**
 * @brief Initialize a proof for a statement with @p aggregation commitments.
 *
 * The statement fixes the number of folding rounds and final scalars.
 * The encoding contains only points and scalars, with no length fields.
 */
Proof initialize_proof(const PublicParameters& pp, std::size_t aggregation);

/**
 * @brief Prove the range of every committed value.
 *
 * The prover commits to the digits and their multiplicities before deriving
 * alpha. After committing to the reciprocals and masking the circuit witness,
 * the prover opens the combined commitment at the challenge tau.
 *
 * @throws std::invalid_argument If a value is outside [0, 2^range_bits)
 *         or if the dimensions or contexts disagree with pp.
 * @note The verifier checks the relation to the supplied commitments.
 * @warning The scalar arithmetic in Taihang Core is variable-time.
 */
Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context = {});

/** @brief Verify the aggregated range proof with the same associated context. */
bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context = {});

} // namespace taihang::zkp::range_proofs::bulletproof_plus_plus

#endif // TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_BULLET_PROOF_PLUS_PLUS_HPP
