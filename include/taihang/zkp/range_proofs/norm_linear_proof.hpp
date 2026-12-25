/****************************************************************************
 * @file      norm_linear_proof.hpp
 * @brief     Weighted norm linear argument from Section 4 of Bulletproofs++.
 *
 * Given C, a vector c, and a nonzero scalar rho, the prover knows l and n
 * satisfying
 *
 *   C = u*sigma + <H, l> + <G, n>,
 *   sigma = <c, l> + sum_i mu^(i+1) * n_i^2,    mu = rho^2.
 *
 * For the challenge gamma, one round replaces the public commitment by
 *
 *   C' = C + gamma*X + (gamma^2 - 1)*R.
 *
 * The prover folds the even and odd coordinates of both vectors and
 * replaces rho by rho^2. Once fewer than six scalars remain, the prover
 * sends them to the verifier.
 * This argument provides compression only. In a range proof the outer
 * protocol masks the witness before invoking the argument.
 *****************************************************************************/

#ifndef TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_NORM_LINEAR_PROOF_HPP
#define TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_NORM_LINEAR_PROOF_HPP

#include <cstddef>
#include <iosfwd>
#include <memory>
#include <string_view>
#include <vector>

#include <taihang/crypto/ec_group.hpp>
#include <taihang/crypto/zn.hpp>

namespace taihang::zkp::range_proofs::norm_linear {

/** @brief Generator bases for the norm and linear terms. */
struct PublicParameters {
    /// OpenSSL curve identifier for P-256.
    int curve_id = 0;

    /// Shared elliptic-curve context and scalar field modulo the group order.
    std::shared_ptr<ECGroup> group_ctx;
    std::shared_ptr<Zn> ring_ctx;

    /// Generator carrying sigma.
    ECPoint u;

    /// Generator basis for the norm vector n.
    std::vector<ECPoint> vector_g;

    /// Generator basis for the linear vector l.
    std::vector<ECPoint> vector_h;
};

/** @brief Commitment C, coefficients of l, and square root of the weight. */
struct Statement {
    ECPoint commitment;
    /// One public coefficient for each entry of the linear witness l.
    std::vector<ZnElement> c;
    /// The first norm coordinate has weight rho^2, the next rho^4, and so on.
    ZnElement rho;
};

/** @brief Linear and norm vectors in the opening of C. */
struct Witness {
    std::vector<ZnElement> l;
    std::vector<ZnElement> n;
};

/** @brief Commitments X and R for each round and the final opening. */
struct Proof {
    /// Coefficients of gamma and gamma^2 - 1 in the folded commitment.
    std::vector<ECPoint> x;
    std::vector<ECPoint> r;

    /// The two folded vectors contain fewer than six scalars in total.
    std::vector<ZnElement> l;
    std::vector<ZnElement> n;

    bool operator==(const Proof& other) const = default;

    friend std::ostream& operator<<(std::ostream& os, const Proof& proof);
    /** @note Call initialize_proof() first. A failed read leaves the proof unchanged. */
    friend std::istream& operator>>(std::istream& is, Proof& proof);
};

/**
 * @brief Derive independent P-256 generators for two nonempty vectors.
 * @param curve_id OpenSSL identifier of P-256.
 * @param norm_length Number of entries in n.
 * @param linear_length Number of entries in l and c.
 * @note Each vector is padded separately. Neither length has to be a power of two.
 */
PublicParameters setup(int curve_id,
                       std::size_t norm_length,
                       std::size_t linear_length);

/** @brief Initialize the point and scalar contexts for deserialization. */
Proof initialize_proof(const PublicParameters& pp);

/**
 * @brief Prove the weighted norm linear relation by symmetric folding.
 *
 * The statement and optional context precede the first X and R in the
 * Fiat-Shamir transcript. A direct opening of fewer than six scalars
 * has no challenge and discloses both vectors independently of context.
 */
Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context = {});

/** @brief Verify the folded opening with one MSM on the original generators. */
bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context = {});

namespace detail {

/** @brief Reuse the value base u and blinding base H_0 of a range proof. */
PublicParameters setup(const std::shared_ptr<ECGroup>& group,
                       const std::shared_ptr<Zn>& ring,
                       const ECPoint& u,
                       const ECPoint& h0,
                       std::size_t norm_length,
                       std::size_t linear_length);

/** @brief Initialize a proof using a prefix of the norm generators. */
Proof initialize_proof(const PublicParameters& pp,
                       std::size_t norm_length);

/**
 * @brief Derive successive challenges from an append-only transcript.
 *
 * Each digest includes the entire parent transcript. Keep the running hash
 * between calls and finalize a copy for the current challenge.
 */
class Transcript {
public:
    Transcript(std::ostringstream& stream, const Zn& ring);
    ~Transcript();

    std::ostringstream& stream;
    ZnElement challenge(std::string_view label, unsigned excluded_negatives = 0);

private:
    struct State;
    const Zn& ring;
    std::unique_ptr<State> state;
};

/**
 * @brief Derive and append a nonzero Fiat-Shamir challenge.
 *
 * Exclude -1, ..., -excluded_negatives when the reciprocal argument
 * requires a nonzero denominator for every digit.
 */
ZnElement challenge(std::ostringstream& transcript, const Zn& ring,
                    std::string_view label, unsigned excluded_negatives = 0);

/** @brief Read one fixed-width point in the current Taihang encoding. */
std::istream& read_point(std::istream& is, ECPoint& point);

/**
 * @brief Prove an opening determined by the parent transcript.
 *
 * The parent binds the public parameters and all inputs determining C,
 * rho and c. The norm vector uses the first witness.n.size() generators.
 */
Proof prove_embedded(const PublicParameters& pp,
                     const std::vector<ZnElement>& c,
                     const ZnElement& rho,
                     Witness witness,
                     std::string_view parent_context);

/**
 * @brief Verify an opening of C = u*p_s + <G, p_n> + <points, scalars>.
 *
 * Absorb the public polynomial evaluations and the remaining terms of C
 * into the final MSM. The length of p_n determines the active generators.
 */
bool verify_embedded(const PublicParameters& pp,
                     const std::vector<ZnElement>& c,
                     const ZnElement& rho,
                     const ZnElement& p_s,
                     const std::vector<ZnElement>& p_n,
                     std::vector<const ECPoint*> points,
                     std::vector<ZnElement> scalars,
                     const Proof& proof,
                     std::string_view parent_context);

/**
 * @brief Check the same opening with the points already bound by a range proof.
 * @pre The parent has checked curve membership of every input point before
 *      deriving its challenges. All points remain fixed during verification.
 */
bool verify_with_checked_points(const PublicParameters& pp,
                                const std::vector<ZnElement>& c,
                                const ZnElement& rho,
                                const ZnElement& p_s,
                                const std::vector<ZnElement>& p_n,
                                std::vector<const ECPoint*> points,
                                std::vector<ZnElement> scalars,
                                const Proof& proof,
                                std::string_view parent_context);

} // namespace detail
} // namespace taihang::zkp::range_proofs::norm_linear

#endif // TAIHANG_PROTOCOLS_ZKP_RANGE_PROOFS_NORM_LINEAR_PROOF_HPP
