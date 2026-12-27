/****************************************************************************
 * @file      bullet_proof_plus_plus.hpp
 * @brief     Aggregated Bulletproofs++ range argument.
 *
 * For Pedersen commitments V_i = g*r_i + h*v_i, 
 * the prover demonstrates that each v_i lies in [0, 2^range_bits). 
 * The reciprocal argument checks membership of the base-16 digits in {0, ..., 15}. 
 * All values share one vector of multiplicities and one weighted norm linear argument.
 *
 * C_L and C_O commit to the digits and their multiplicities. 
 * The challenge alpha fixes the reciprocals committed in C_R. 
 * After the prover sends C_S,
 * the challenge tau reduces the range argument to an opening of C(tau).
 *
 * The construction follows Section 6.4 of Bulletproofs++ 
 * and the batched protocol in Section 5 of Notes on BulletProofs++ Range Proofs. 
 * In the notation of the latter, h is G and g is H_0.
 *****************************************************************************/

#ifndef TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_BULLET_PROOF_PLUS_PLUS_HPP
#define TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_BULLET_PROOF_PLUS_PLUS_HPP

#include <array>
#include <cstddef>
#include <functional>
#include <iosfwd>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

#include <taihang/zkp/range_proofs/norm_linear_proof.hpp>

namespace taihang::zkp::range_proofs::bulletproof_plus_plus {

/** @brief Pedersen bases and generator capacity for aggregated range proofs. */
struct PublicParameters {
    // OpenSSL curve identifier for P-256.
    int curve_id = 0;

    // Each value lies in [0, 2^range_bits).
    std::size_t range_bits = 0;

    // Maximum number of values supported by the generator basis.
    std::size_t max_aggregation = 0;

    // Shared elliptic-curve context and scalar field modulo the group order.
    std::shared_ptr<ECGroup> group_ctx;
    std::shared_ptr<Zn> ring_ctx;

    ECPoint g; // Blinding base of V_i.
    ECPoint h; // Value base of V_i.

    // Basis for the weighted norm linear argument, with u = h and H_0 = g.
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
    ECPoint c_l; // Base-16 digits.
    ECPoint c_o; // Multiplicities of the nonzero digits.
    ECPoint c_r; // Reciprocals of alpha plus each digit.
    ECPoint c_s; // Masks and blinding factors for the error terms.
    norm_linear::Proof norm;

    bool operator==(const Proof& other) const = default;

    friend std::ostream& operator<<(std::ostream& os, const Proof& proof);
    /** @note Call initialize_proof() with the actual number of commitments first. */
    friend std::istream& operator>>(std::istream& is, Proof& proof);
};

/**
 * @brief Set up a P-256 range proof with deterministic generators.
 * @param curve_id OpenSSL identifier of P-256.
 * @param range_bits Bit width of each value, a multiple of four in [4, 64].
 * @param max_aggregation Maximum number of commitments in a statement.
 */
PublicParameters setup(int curve_id,
                       std::size_t range_bits,
                       std::size_t max_aggregation);

/**
 * @brief Use the caller's P-256 group, scalar ring and Pedersen bases.
 *
 * The caller supplies independently generated bases 
 * with no known discrete logarithm relations to the other generators. 
 * Keep the public parameters fixed after setup. 
 * The parameters must outlive the points and scalars that use their contexts.
 */
PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       const ECPoint& g,
                       const ECPoint& h,
                       std::size_t range_bits,
                       std::size_t max_aggregation);

/**
 * @brief Initialize a proof for a statement with @p aggregation commitments.
 *
 * The statement fixes the number of folding rounds and final scalars.
 * The encoding contains only points and scalars, with no length fields.
 * A failed read leaves the proof unchanged.
 */
Proof initialize_proof(const PublicParameters& pp,
                       std::size_t aggregation);

/**
 * @brief Prove the range of every committed value.
 *
 * The prover commits to the digits and their multiplicities before deriving alpha. 
 * After committing to the reciprocals and masking the circuit witness,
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

namespace detail {

/** @brief Check the contexts, Pedersen bases and capacity for the active values. */
bool valid_parameters(const PublicParameters& pp, std::size_t count);

inline constexpr std::size_t kLinearLength = 8;
using Blinding = std::array<ZnElement, kLinearLength>;

/**
 * @brief Encodings shared by the selection challenge and the reciprocal challenge.
 *
 * Only the parent selection proof supplies these bytes. 
 * Its first round has checked the parameters and the points C_L and C_O in the current proof.
 * The encodings are local to one invocation of prove() or verify().
 */
class FirstRound {
public:
    /** @brief Check and encode g, h, C_L and C_O for this selection. */
    bool initialize(const PublicParameters& pp, const Proof& proof);

    /** @pre The parameters and first two commitments remain fixed between rounds. */
    bool matches(const PublicParameters& pp, const Proof& proof) const;
    std::string_view bases() const { return encoded_bases; }
    std::string_view commitments() const { return encoded_commitments; }

private:
    const PublicParameters* parameters = nullptr;
    const Proof* argument = nullptr;
    const Zn* ring = nullptr;
    std::size_t range_bits = 0;
    std::size_t max_aggregation = 0;
    std::vector<ECPoint> points;
    std::string encoded_bases;
    std::string encoded_commitments;
};

/** @brief Norm and blinding coordinates of a circuit commitment. */
struct Opening {
    std::vector<ZnElement> n;
    // r[0] multiplies h. For j = 1,...,7, r[j] multiplies H_{j-1}.
    Blinding r;
};

/** @brief Openings of C_L and C_O, used once by the prover. */
struct ProverState {
    // The first two commitments open to the digits and to m_1,...,m_15.
    Opening left;
    Opening output;
    // Unpadded base-16 digits in value order, least significant digit first.
    std::vector<unsigned> digits;

    ProverState(Opening&& left, Opening&& output, std::vector<unsigned>&& digits);
    ProverState(ProverState&&) = default;
    ProverState(const ProverState&) = delete;
    ProverState& operator=(const ProverState&) = delete;
};

/** @brief Commit to all digits and their multiplicities before the parent chooses weights. */
ProverState prepare(const PublicParameters& pp,
                    const std::vector<ZnElement>& values,
                    Proof& proof);

/**
 * @brief Open one digit block per public commitment, in statement order.
 *
 * For nonempty weights, block i represents sum_j weights[j]*v[i,j].
 * An empty vector denotes the ordinary single-value blocks of Eq. (21).
 * The parent binds the full statement, the weights and the protocol parameters 
 * before the reciprocal challenge. 
 * Consume the state only once.
 */
void respond(const PublicParameters& pp,
             const Statement& statement,
             const Witness& witness,
             const std::vector<ZnElement>& weights,
             ProverState&& state,
             Proof& proof,
             std::ostringstream& transcript,
             const FirstRound* first = nullptr);

/** @brief Check the same value rows using the parent's transcript. */
bool verify_embedded(const PublicParameters& pp,
                     const Statement& statement,
                     const std::vector<ZnElement>& weights,
                     const Proof& proof,
                     std::ostringstream& transcript,
                     const FirstRound* first = nullptr);

/**
 * @brief Open one selected row, followed by the shifted row for a positive interval.
 * @param divisor Optional common denominator of the input blinding factors.
 * @pre The parent transcript fixes the selected commitment V before alpha.
 */
void respond_selected(const PublicParameters& pp,
                      const Witness& witness,
                      const std::vector<ZnElement>& weights,
                      ProverState&& state,
                      Proof& proof,
                      std::ostringstream& transcript,
                      const FirstRound& first,
                      const ZnElement* divisor = nullptr);

/**
 * @brief A selection equation G = x^m V, with the terms of G fixed before alpha.
 *
 * The verifier inverts x^m with the circuit denominators. 
 * The parent appends the terms of scale*G and checks the remaining selection equation. 
 * Only the coefficient of G depends on the range challenges.
 */
struct Selection {
    ZnElement divisor;
    std::function<bool(const ZnElement& scale, std::vector<const ECPoint*>& points,
                       std::vector<ZnElement>& scalars)> append;
};

/** @brief Include the selected commitment in the norm verification equation. */
bool verify_selected(const PublicParameters& pp,
                     const Selection& selection,
                     const std::vector<ZnElement>& weights,
                     const Proof& proof,
                     std::ostringstream& transcript,
                     const FirstRound& first);

} // namespace detail

} // namespace taihang::zkp::range_proofs::bulletproof_plus_plus

#endif // TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_BULLET_PROOF_PLUS_PLUS_HPP
