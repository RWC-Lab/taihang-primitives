/****************************************************************************
 * @file      norm_linear_proof.cpp
 * @brief     Weighted norm linear argument from Section 4 of Bulletproofs++.
 *****************************************************************************/

#include <taihang/zkp/range_proofs/norm_linear_proof.hpp>

#include <openssl/evp.h>
#include <openssl/obj_mac.h>

#include <algorithm>
#include <cstdint>
#include <istream>
#include <locale>
#include <ostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>

#include <taihang/common/check.hpp>
#include <taihang/common/config.hpp>

namespace taihang::zkp::range_proofs::norm_linear {
namespace {

using ScalarVector = std::vector<ZnElement>;
using PointVector = std::vector<ECPoint>;

struct Dimensions {
    std::size_t n;
    std::size_t l;
    std::size_t rounds;
};

Dimensions final_dimensions(std::size_t n, std::size_t l) {
    // Section 4.3 stops at strictly fewer than six scalars.
    // The two vectors are padded independently before each even/odd split.
    std::size_t rounds = 0;
    while (n + l >= 6) {
        n = (n + 1) / 2;
        l = (l + 1) / 2;
        ++rounds;
    }
    return {n, l, rounds};
}

bool valid_scalar(const ZnElement& x, const Zn* ring) {
    return ring && x.ring_ctx == ring && x.value.bn_ptr && x.value.is_non_negative() &&
           x.value < ring->modulus;
}

bool valid_scalars(const ScalarVector& v, const Zn* ring) {
    return std::all_of(v.begin(), v.end(), [ring](const ZnElement& x) {
        return valid_scalar(x, ring);
    });
}

bool valid_point(const ECPoint& p, const ECGroup* group) {
    return group && p.group_ctx == group && p.pt_ptr && p.is_on_curve();
}

// A range proof can use fewer values than the setup capacity.
// Check the active prefix of G and the entire linear basis H.
bool valid_parameters(const PublicParameters& pp, std::size_t norm_length) {
    const auto* group = pp.group_ctx.get();
    const auto generator = [group](const ECPoint& point) {
        return valid_point(point, group) && !point.is_at_infinity();
    };
    return group && pp.ring_ctx && pp.ring_ctx->element_byte_len == 32 &&
           pp.curve_id == NID_X9_62_prime256v1 &&
           pp.curve_id == group->curve_id && pp.ring_ctx->modulus == group->order &&
           norm_length && norm_length <= pp.vector_g.size() &&
           !pp.vector_h.empty() && generator(pp.u) &&
           std::all_of(pp.vector_g.data(), pp.vector_g.data() + norm_length, generator) &&
           std::all_of(pp.vector_h.begin(), pp.vector_h.end(), generator);
}

bool valid_inputs(const PublicParameters& pp, std::size_t norm_length,
                  const ScalarVector& c, const ZnElement& rho) {
    const auto* ring = pp.ring_ctx.get();
    return c.size() == pp.vector_h.size() && valid_scalar(rho, ring) &&
           !rho.value.is_zero() && valid_scalars(c, ring) && valid_parameters(pp, norm_length);
}

bool valid_statement(const PublicParameters& pp, const Statement& statement) {
    return valid_point(statement.commitment, pp.group_ctx.get()) &&
           valid_inputs(pp, pp.vector_g.size(), statement.c, statement.rho);
}

bool valid_proof(const PublicParameters& pp, std::size_t n, const Proof& proof) {
    const auto shape = final_dimensions(n, pp.vector_h.size());
    if (proof.x.size() != shape.rounds || proof.r.size() != shape.rounds ||
        proof.n.size() != shape.n || proof.l.size() != shape.l) {
        return false;
    }
    for (std::size_t i = 0; i < shape.rounds; ++i) {
        if (!valid_point(proof.x[i], pp.group_ctx.get()) ||
            !valid_point(proof.r[i], pp.group_ctx.get())) {
            return false;
        }
    }
    return valid_scalars(proof.l, pp.ring_ctx.get()) &&
           valid_scalars(proof.n, pp.ring_ctx.get());
}

// The encoding has no length fields.
// The caller supplies both dimensions and the contexts for all round commitments and final scalars.
bool initialized(const Proof& proof) {
    if (proof.x.size() != proof.r.size() || proof.l.empty() || proof.n.empty() ||
        proof.l.size() + proof.n.size() >= 6) {
        return false;
    }
    const auto* ring = proof.l.front().ring_ctx;
    const auto scalar = [ring](const ZnElement& x) {
        return ring && x.ring_ctx == ring && x.value.bn_ptr;
    };
    if (!std::all_of(proof.l.begin(), proof.l.end(), scalar) ||
        !std::all_of(proof.n.begin(), proof.n.end(), scalar)) {
        return false;
    }
    if (proof.x.empty()) {
        return true;
    }
    const auto* group = proof.x.front().group_ctx;
    const auto point = [group](const ECPoint& p) {
        return p.group_ctx == group && p.pt_ptr;
    };
    return group && group->order == ring->modulus &&
           std::all_of(proof.x.begin(), proof.x.end(), point) &&
           std::all_of(proof.r.begin(), proof.r.end(), point);
}

ECPoint derive_generator(const std::string& label, const ECGroup& group) {
    static const std::string kDst = "TAIHANG-NORM-LINEAR-V01-P256_XMD:SHA-256_SSWU_RO_";
    return hash_to_curve_standard("taihang/norm-linear/" + label, kDst, group);
}

// For a standalone proof, bind the public linear form and norm weight to the statement
// before the first pair (X, R).
std::string statement_context(const PublicParameters& pp, const Statement& statement,
                              std::string_view context) {
    std::ostringstream input;
    input.imbue(std::locale::classic());
    input << "taihang/norm-linear/v1/P-256/" << pp.vector_g.size() << '/'
          << pp.vector_h.size() << '/' << context.size() << '/' << context << pp.u;
    for (const auto& g : pp.vector_g) {
        input << g;
    }
    for (const auto& h : pp.vector_h) {
        input << h;
    }
    input << statement.commitment << statement.rho;
    for (const auto& x : statement.c) {
        input << x;
    }
    return input.str();
}

/** Fold the even and odd coordinates in place, using zero for a missing odd entry. */
void fold(ScalarVector& v, const ZnElement& even, const ZnElement& odd) {
    const auto length = v.size();
    for (std::size_t i = 0; i < length; i += 2) {
        ZnElement next = even * v[i];
        if (i + 1 < length) {
            next += odd * v[i + 1];
        }
        v[i / 2] = std::move(next);
    }
    v.resize((length + 1) / 2);
}

/**
 * After k rounds, the i-th reduced base is the sum of the original bases
 * with indices i*2^k + j weighted by w[j].
 * The first challenge corresponds to the least significant bit of j.
 * Append one factor for the next bit.
 */
void extend(ScalarVector& w, const ZnElement& even, const ZnElement& odd) {
    const auto length = w.size();
    w.resize(2 * length);
    for (std::size_t j = 0; j < length; ++j) {
        w[length + j] = w[j] * odd;
        w[j] *= even;
    }
}

/**
 * Apply the pending generator folds inside the MSM for X or R.
 * Combining three rounds at a time shares the doublings in each eight-term MSM.
 */
struct Basis {
    const PointVector& original;
    std::size_t length;
    ScalarVector weights;
    PointVector reduced;

    const PointVector& points() const { return reduced.empty() ? original : reduced; }

    void append(std::vector<const ECPoint*>& bases, ScalarVector& scalars,
                const ScalarVector& coefficients, bool odd_only) const {
        // Expand coefficient j on the block of bases represented by the j-th folded generator.
        // R uses only the odd generators.
        const auto width = weights.size();
        for (std::size_t j = odd_only ? 1 : 0; j < coefficients.size(); j += odd_only ? 2 : 1) {
            for (std::size_t i = j * width; i < std::min(length, (j + 1) * width); ++i) {
                bases.push_back(&points()[i]);
                scalars.push_back(width == 1 ? coefficients[j] :
                                  coefficients[j] * weights[i % width]);
            }
        }
    }

    void reduce(const ZnElement& even, const ZnElement& odd) {
        extend(weights, even, odd);
        if (weights.size() < 8) {
            return;
        }

        // Combine each block into one point.
        // In the last block the missing coordinates have coefficient zero.
        const auto width = weights.size();
        const auto next_length = (length + width - 1) / width;
        PointVector next(next_length, ECPoint(original.front().group_ctx));
        #pragma omp parallel for if(next_length >= 16) num_threads(config::thread_num)
        for (std::size_t j = 0; j < next_length; ++j) {
            const auto count = std::min(width, length - width * j);
            std::vector<const ECPoint*> bases(count);
            for (std::size_t i = 0; i < count; ++i) {
                bases[i] = &points()[j * width + i];
            }
            if (count == width) {
                next[j] = ec_point_msm(bases, weights);
            } else {
                const ScalarVector tail(weights.data(), weights.data() + count);
                next[j] = ec_point_msm(bases, tail);
            }
        }

        // The new points already include all pending factors.
        // Start the next block with unit weight.
        reduced = std::move(next);
        length = next_length;
        weights = {even.ring_ctx->get_one()};
    }
};

/** Commit to the coefficients of gamma and gamma^2 - 1 in Eqs. (19)-(23). */
std::pair<ECPoint, ECPoint> round_commitments(
    const ECPoint& u, const Basis& g, const Basis& h, const Witness& witness,
    const ScalarVector& c, const ZnElement& rho, const ZnElement& inverse) {
    const auto& [l, n] = witness;
    const auto zero = rho.ring_ctx->get_zero();
    const auto mu = rho * rho;
    const auto next_mu = mu * mu;
    auto weight = next_mu;
    auto cross = zero;
    auto square = zero;
    ScalarVector x_n(n.size(), zero), x_l(l.size(), zero);

    // The first pair has weight mu^2 in the reduced norm.
    for (std::size_t i = 1; i < n.size(); i += 2) {
        x_n[i - 1] = rho * n[i];
        x_n[i] = inverse * n[i - 1];
        const auto weighted = weight * n[i];
        cross += weighted * x_n[i];
        square += weighted * n[i];
        weight *= next_mu;
    }

    // In (rho^(-1)*n_even + gamma*n_odd)^2 the mixed term occurs twice.
    // For <c_even + gamma*c_odd, l_even + gamma*l_odd> each cross term occurs once.
    cross += cross;
    for (std::size_t i = 1; i < l.size(); i += 2) {
        x_l[i - 1] = l[i];
        x_l[i] = l[i - 1];
        cross += c[i - 1] * l[i] + c[i] * l[i - 1];
        square += c[i] * l[i];
    }

    std::vector<const ECPoint*> bases{&u};
    ScalarVector scalars{cross};
    bases.reserve(1 + g.length + h.length);
    scalars.reserve(bases.capacity());
    g.append(bases, scalars, x_n, false);
    h.append(bases, scalars, x_l, false);
    auto x = ec_point_msm(bases, scalars);

    // R contains the odd terms of C.
    // Replacing their coefficient 1 by gamma^2 gives the correction (gamma^2 - 1)*R.
    bases.resize(1);
    scalars.resize(1);
    scalars[0] = square;
    g.append(bases, scalars, n, true);
    h.append(bases, scalars, l, true);
    return {std::move(x), ec_point_msm(bases, scalars)};
}

} // namespace

PublicParameters detail::setup(const std::shared_ptr<ECGroup>& group,
                               const std::shared_ptr<Zn>& ring,
                               const ECPoint& u, const ECPoint& h0,
                               std::size_t norm_length, std::size_t linear_length) {
    if (!group || !ring || group->curve_id != NID_X9_62_prime256v1 ||
        ring->element_byte_len != 32 || ring->modulus != group->order ||
        !valid_point(u, group.get()) ||
        !valid_point(h0, group.get()) || u.is_at_infinity() || h0.is_at_infinity() ||
        u == h0 || u == -h0 || !norm_length || !linear_length ||
        linear_length > PointVector().max_size() ||
        norm_length > PointVector().max_size() - linear_length) {
        throw std::invalid_argument("invalid norm linear parameters");
    }

    PublicParameters pp{group->curve_id, group, ring, u, {}, {h0}};
    pp.vector_g.reserve(norm_length);
    pp.vector_h.reserve(linear_length);
    // Caller-supplied Pedersen bases must be distinct from all derived generators,
    // including their negatives.
    const auto negative_u = -u;
    const auto negative_h0 = -h0;
    const auto generator = [&](const std::string& label) {
        auto point = derive_generator(label, *group);
        if (point.is_at_infinity() || point == u || point == h0 ||
            point == negative_u || point == negative_h0) {
            throw std::invalid_argument("invalid norm linear generator");
        }
        return point;
    };
    for (std::size_t i = 0; i < norm_length; ++i) {
        pp.vector_g.push_back(generator("G/" + std::to_string(i)));
    }
    for (std::size_t i = 1; i < linear_length; ++i) {
        pp.vector_h.push_back(generator("H/" + std::to_string(i)));
    }
    return pp;
}

PublicParameters setup(int curve_id,
                       std::size_t norm_length,
                       std::size_t linear_length) {
    if (curve_id != NID_X9_62_prime256v1) {
        throw std::invalid_argument("norm linear argument requires P-256");
    }
    auto group = std::make_shared<ECGroup>(curve_id);
    auto ring = std::make_shared<Zn>(group->order);
    return detail::setup(group, ring, derive_generator("u", *group),
                         derive_generator("H/0", *group), norm_length, linear_length);
}

Proof detail::initialize_proof(const PublicParameters& pp, std::size_t norm_length) {
    if (!pp.group_ctx || !pp.ring_ctx || !norm_length ||
        norm_length > pp.vector_g.size() || pp.vector_h.empty()) {
        throw std::invalid_argument("invalid norm linear proof dimensions");
    }
    const auto shape = final_dimensions(norm_length, pp.vector_h.size());
    return {PointVector(shape.rounds, ECPoint(pp.group_ctx)),
            PointVector(shape.rounds, ECPoint(pp.group_ctx)),
            ScalarVector(shape.l, pp.ring_ctx->get_zero()),
            ScalarVector(shape.n, pp.ring_ctx->get_zero())};
}

Proof initialize_proof(const PublicParameters& pp) {
    return detail::initialize_proof(pp, pp.vector_g.size());
}

// Taihang's one-shot hash and the incremental transcript use the same provider.
// EVP_MD_CTX_copy_ex leaves the running state available for the next round.
struct detail::Transcript::State {
    using Context = std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)>;
    Context running{EVP_MD_CTX_new(), EVP_MD_CTX_free};
    Context snapshot{EVP_MD_CTX_new(), EVP_MD_CTX_free};
    std::size_t offset = 0;

    State() {
        const auto* md = kDefaultHash == cryptohash::Provider::SHA256 ? EVP_sha256() : EVP_sm3();
        TAIHANG_CHECK(running && snapshot && EVP_DigestInit_ex(running.get(), md, nullptr) == 1,
                      "Cannot initialize the Bulletproofs++ transcript");
    }

    BigInt digest(std::string_view bytes) {
        const auto suffix = bytes.substr(offset);
        std::uint8_t output[cryptohash::kDigestOutputLen];
        unsigned length = 0;
        TAIHANG_CHECK(EVP_DigestUpdate(running.get(), suffix.data(), suffix.size()) == 1 &&
                      EVP_MD_CTX_copy_ex(snapshot.get(), running.get()) == 1 &&
                      EVP_DigestFinal_ex(snapshot.get(), output, &length) == 1 &&
                      length == sizeof(output), "Cannot hash the Bulletproofs++ transcript");
        offset = bytes.size();
        BigInt result;
        result.from_bytes(output, length);
        return result;
    }
};

detail::Transcript::Transcript(std::ostringstream& stream, const Zn& ring)
    : stream(stream), ring(ring), state(std::make_unique<State>()) {}

detail::Transcript::~Transcript() = default;

namespace {

ZnElement derive_challenge(std::ostringstream& transcript, const Zn& ring,
                           std::string_view label, unsigned excluded_negatives,
                           const auto& hash_transcript) {
    // Rejection sampling gives a uniform scalar in the specified domain.
    // For alpha, exclude all public poles -j, including zero.
    transcript << '/' << label << '/';
    const auto upper = ring.modulus - BigInt(excluded_negatives);
    if (upper.get_bit_length() != 256) {
        throw std::invalid_argument("expected the P-256 scalar field");
    }
    auto digest = hash_transcript();
    while (digest.is_zero() || digest >= upper) {
        transcript << '/';
        digest = hash_transcript();
    }
    const ZnElement result(ring, digest);
    transcript << result;
    return result;
}

} // namespace

ZnElement detail::Transcript::challenge(std::string_view label, unsigned excluded_negatives) {
    return derive_challenge(stream, ring, label, excluded_negatives, [&] {
        return state->digest(stream.view());
    });
}

ZnElement detail::challenge(std::ostringstream& transcript, const Zn& ring,
                            std::string_view label, unsigned excluded_negatives) {
    return derive_challenge(transcript, ring, label, excluded_negatives, [&] {
        const auto bytes = transcript.view();
        return hash_to_bigint(reinterpret_cast<const std::uint8_t*>(bytes.data()), bytes.size());
    });
}

std::istream& detail::read_point(std::istream& is, ECPoint& point) {
    if (!point.group_ctx || !point.pt_ptr) {
        is.setstate(std::ios::failbit);
        return is;
    }
    std::vector<std::uint8_t> bytes(point.group_ctx->get_point_byte_len());
    const auto size = static_cast<std::streamsize>(bytes.size());
    if (!is.read(reinterpret_cast<char*>(bytes.data()), size)) {
        return is;
    }
    // Require the canonical point encoding used in the transcript.
    try {
        point.from_bytes(bytes.data());
        if (point.to_bytes() != bytes) {
            is.setstate(std::ios::failbit);
        }
    } catch (const CryptoException&) {
        is.setstate(std::ios::failbit);
    }
    return is;
}

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    if (!initialized(proof) || !valid_scalars(proof.l, proof.l.front().ring_ctx) ||
        !valid_scalars(proof.n, proof.n.front().ring_ctx)) {
        os.setstate(std::ios::failbit);
        return os;
    }
    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        os << proof.x[i] << proof.r[i];
    }
    for (const auto& x : proof.l) {
        os << x;
    }
    for (const auto& x : proof.n) {
        os << x;
    }
    return os;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    if (!initialized(proof)) {
        is.setstate(std::ios::failbit);
        return is;
    }

    // Read each pair (X_i, R_i) in transcript order, then the linear and norm openings.
    // Keep the original proof if any component is missing.
    auto decoded = proof;
    for (std::size_t i = 0; i < decoded.x.size(); ++i) {
        if (!detail::read_point(is, decoded.x[i]) || !detail::read_point(is, decoded.r[i])) {
            return is;
        }
    }
    for (auto* values : {&decoded.l, &decoded.n}) {
        for (auto& x : *values) {
            if (!(is >> x)) {
                return is;
            }
        }
    }
    proof = std::move(decoded);
    return is;
}

Proof detail::prove_embedded(const PublicParameters& pp,
                             const ScalarVector& c, const ZnElement& rho,
                             Witness witness, std::string_view parent_context) {
    if (witness.l.size() != c.size() || !valid_inputs(pp, witness.n.size(), c, rho) ||
        !valid_scalars(witness.l, pp.ring_ctx.get()) ||
        !valid_scalars(witness.n, pp.ring_ctx.get())) {
        throw std::invalid_argument("invalid norm linear opening");
    }

    std::ostringstream transcript;
    transcript << parent_context;
    Transcript rounds(transcript, *pp.ring_ctx);
    const auto one = pp.ring_ctx->get_one();
    Basis g{pp.vector_g, witness.n.size(), {one}, {}};
    Basis h{pp.vector_h, witness.l.size(), {one}, {}};
    auto coefficients = c;
    auto root = rho;
    auto inverse = rho.inv();
    Proof proof = detail::initialize_proof(pp, witness.n.size());

    // When the two vectors already fit in the final response, no X, R or gamma is needed.
    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        auto [x, r] = round_commitments(pp.u, g, h, witness, coefficients, root, inverse);
        transcript << x << r;
        proof.x[i] = std::move(x);
        proof.r[i] = std::move(r);
        const auto gamma = rounds.challenge("gamma");

        // G' = rho*G_even + gamma*G_odd.
        // Its opening uses the inverse factor on n_even.
        // The linear coordinates have unit weight.
        fold(witness.n, inverse, gamma);
        fold(witness.l, one, gamma);

        // Only the next pair (X, R) needs the reduced bases and coefficients.
        // Squaring rho changes the norm weight from mu to mu^2.
        if (i + 1 < proof.x.size()) {
            fold(coefficients, one, gamma);
            g.reduce(root, gamma);
            h.reduce(one, gamma);
            root *= root;
            inverse *= inverse;
        }
    }
    proof.l = std::move(witness.l);
    proof.n = std::move(witness.n);
    return proof;
}

bool detail::verify_embedded(const PublicParameters& pp,
                             const ScalarVector& c, const ZnElement& rho,
                             const ZnElement& p_s, const ScalarVector& p_n,
                             std::vector<const ECPoint*> points, ScalarVector scalars,
                             const Proof& proof, std::string_view parent_context) {
    if (!std::all_of(points.begin(), points.end(), [&](const ECPoint* point) {
            return point && valid_point(*point, pp.group_ctx.get());
        })) {
        return false;
    }
    return verify_with_checked_points(pp, c, rho, p_s, p_n, std::move(points),
                                      std::move(scalars), proof, parent_context);
}

bool detail::verify_with_checked_points(const PublicParameters& pp,
                                        const ScalarVector& c, const ZnElement& rho,
                                        const ZnElement& p_s, const ScalarVector& p_n,
                                        std::vector<const ECPoint*> points, ScalarVector scalars,
                                        const Proof& proof, std::string_view parent_context) {
    // The parent checked the points of C. 
    // Check the group of each reference
    // and the curve membership of the folding commitments X and R.
    const auto* ring = pp.ring_ctx.get();
    if (points.size() != scalars.size() || !valid_inputs(pp, p_n.size(), c, rho) ||
        !valid_scalar(p_s, ring) || !valid_scalars(p_n, ring) || !valid_scalars(scalars, ring) ||
        !std::all_of(points.begin(), points.end(), [&](const ECPoint* point) {
            return point && point->pt_ptr && point->group_ctx == pp.group_ctx.get();
        }) || !valid_proof(pp, p_n.size(), proof)) {
        return false;
    }

    std::ostringstream transcript;
    transcript << parent_context;
    Transcript rounds(transcript, *pp.ring_ctx);
    const auto one = pp.ring_ctx->get_one();
    ScalarVector g_weights{one}, h_weights{one};
    auto root = rho;
    points.reserve(points.size() + 2 * proof.x.size() + c.size() + p_n.size() + 1);
    scalars.reserve(points.capacity());

    // Each fold adds gamma*X + (gamma^2 - 1)*R to C.
    // Expand the generator coefficients on the original basis as in Eq. (26).
    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        transcript << proof.x[i] << proof.r[i];
        const auto gamma = rounds.challenge("gamma");
        points.push_back(&proof.x[i]);
        scalars.push_back(gamma);
        points.push_back(&proof.r[i]);
        scalars.push_back(gamma * gamma - one);
        extend(g_weights, root, gamma);
        extend(h_weights, one, gamma);
        root *= root;
    }

    // Subtract the opening of the final commitment.
    // The folded linear term uses the same factors as H.
    // The final weight is root^2.
    const auto width = g_weights.size();
    const auto mu = root * root;
    auto weight = mu;
    auto sigma = pp.ring_ctx->get_zero();
    for (const auto& x : proof.n) {
        sigma += weight * x * x;
        weight *= mu;
    }

    // The quotient i / width selects the final scalar.
    // The remainder selects the product of folding factors for the original generator at i.
    for (std::size_t i = 0; i < c.size(); ++i) {
        const auto x = proof.l[i / width] * h_weights[i % width];
        sigma += c[i] * x;
        points.push_back(&pp.vector_h[i]);
        scalars.push_back(-x);
    }

    // Include the public offset p_n on G and p_s on u.
    // This also accounts for P(tau) when the argument is used in Bulletproofs++.
    for (std::size_t i = 0; i < p_n.size(); ++i) {
        points.push_back(&pp.vector_g[i]);
        scalars.push_back(p_n[i] - proof.n[i / width] * g_weights[i % width]);
    }
    points.push_back(&pp.u);
    scalars.push_back(p_s - sigma);
    return ec_point_msm(points, scalars).is_at_infinity();
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    if (!valid_statement(pp, statement) || witness.l.size() != pp.vector_h.size() ||
        witness.n.size() != pp.vector_g.size() || !valid_scalars(witness.l, pp.ring_ctx.get()) ||
        !valid_scalars(witness.n, pp.ring_ctx.get())) {
        throw std::invalid_argument("invalid norm linear statement or witness");
    }
    return detail::prove_embedded(pp, statement.c, statement.rho, witness,
                                  statement_context(pp, statement, context));
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    if (!valid_statement(pp, statement)) {
        return false;
    }
    const auto zero = pp.ring_ctx->get_zero();
    return detail::verify_embedded(pp, statement.c, statement.rho, zero,
                                   ScalarVector(pp.vector_g.size(), zero),
                                   {&statement.commitment}, {pp.ring_ctx->get_one()},
                                   proof, statement_context(pp, statement, context));
}

} // namespace taihang::zkp::range_proofs::norm_linear
