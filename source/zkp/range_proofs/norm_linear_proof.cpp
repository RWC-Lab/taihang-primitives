/****************************************************************************
 * @file      norm_linear_proof.cpp
 * @brief     Weighted norm linear argument from Section 4 of Bulletproofs++.
 *****************************************************************************/

#include <taihang/zkp/range_proofs/norm_linear_proof.hpp>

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
    // Section 4.3 stops at strictly fewer than six scalars. The two
    // vectors are padded independently before each even/odd split.
    std::size_t rounds = 0;
    while (n + l >= 6) {
        n = (n + 1) / 2;
        l = (l + 1) / 2;
        ++rounds;
    }
    return {n, l, rounds};
}

bool valid_scalar(const ZnElement& x, const Zn* ring) {
    return x.ring_ctx == ring && x.value.bn_ptr && x.value.is_non_negative() &&
           x.value < ring->modulus;
}

bool valid_scalars(const ScalarVector& v, const Zn* ring) {
    return std::all_of(v.begin(), v.end(), [ring](const ZnElement& x) {
        return valid_scalar(x, ring);
    });
}

bool valid_point(const ECPoint& p, const ECGroup* group) {
    return p.group_ctx == group && p.pt_ptr && p.is_on_curve();
}

bool valid_parameters(const PublicParameters& pp) {
    const auto* group = pp.group_ctx.get();
    const auto generator = [group](const ECPoint& point) {
        return valid_point(point, group) && !point.is_at_infinity();
    };
    return group && pp.ring_ctx && pp.ring_ctx->element_byte_len == 32 &&
           pp.curve_id == NID_X9_62_prime256v1 &&
           pp.curve_id == group->curve_id && pp.ring_ctx->modulus == group->order &&
           !pp.vector_g.empty() && !pp.vector_h.empty() && generator(pp.u) &&
           std::all_of(pp.vector_g.begin(), pp.vector_g.end(), generator) &&
           std::all_of(pp.vector_h.begin(), pp.vector_h.end(), generator);
}

bool valid_statement(const PublicParameters& pp, const Statement& statement) {
    const auto* ring = pp.ring_ctx.get();
    return valid_parameters(pp) && valid_point(statement.commitment, pp.group_ctx.get()) &&
           statement.c.size() == pp.vector_h.size() && valid_scalars(statement.c, ring) &&
           valid_scalar(statement.rho, ring) && !statement.rho.value.is_zero();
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

ECPoint derive_generator(const std::string& label, const ECGroup& group) {
    static const std::string kDst = "TAIHANG-NORM-LINEAR-V01-P256_XMD:SHA-256_SSWU_RO_";
    return hash_to_curve_standard("taihang/norm-linear/" + label, kDst, group);
}

std::string statement_context(const PublicParameters& pp, const Statement& statement,
                              std::string_view context) {
    std::ostringstream input;
    input.imbue(std::locale::classic());
    input << "taihang/norm-linear/v1/P-256/" << pp.vector_g.size() << '/'
          << pp.vector_h.size() << '/' << context.size() << '/' << context << pp.u;
    for (const auto& g : pp.vector_g) input << g;
    for (const auto& h : pp.vector_h) input << h;
    input << statement.commitment << statement.rho;
    for (const auto& x : statement.c) input << x;
    return input.str();
}

/** Fold the even and odd coordinates in place, using zero for a missing odd entry. */
void fold(ScalarVector& v, const ZnElement& even, const ZnElement& odd) {
    const auto length = v.size();
    for (std::size_t i = 0; i < length; i += 2) {
        ZnElement next = even * v[i];
        if (i + 1 < length) next += odd * v[i + 1];
        v[i / 2] = std::move(next);
    }
    v.resize((length + 1) / 2);
}

/**
 * After k rounds, the i-th reduced base is the sum of the original bases
 * with indices i*2^k + j weighted by w[j]. The first challenge corresponds
 * to the least significant bit of j. Append one factor for the next bit.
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
 * Apply the pending generator folds inside the MSM for X or R. Combining
 * three rounds at a time shares the doublings in each eight-term MSM.
 */
struct Basis {
    const PointVector& original;
    std::size_t length;
    ScalarVector weights;
    PointVector reduced;

    const PointVector& points() const { return reduced.empty() ? original : reduced; }

    void append(std::vector<const ECPoint*>& bases, ScalarVector& scalars,
                const ScalarVector& coefficients, bool odd_only) const {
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
        if (weights.size() < 8) return;

        const auto width = weights.size();
        const auto next_length = (length + width - 1) / width;
        PointVector next(next_length, ECPoint(original.front().group_ctx));
        #pragma omp parallel for if(next_length >= 16) num_threads(config::thread_num)
        for (std::size_t j = 0; j < next_length; ++j) {
            const auto count = std::min(width, length - width * j);
            std::vector<const ECPoint*> bases(count);
            for (std::size_t i = 0; i < count; ++i) bases[i] = &points()[j * width + i];
            if (count == width) {
                next[j] = ec_point_msm(bases, weights);
            } else {
                const ScalarVector tail(weights.data(), weights.data() + count);
                next[j] = ec_point_msm(bases, tail);
            }
        }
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
    // Caller-supplied Pedersen bases must be distinct from all derived
    // generators, including their negatives.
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

PublicParameters setup(int curve_id, std::size_t norm_length, std::size_t linear_length) {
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

ZnElement detail::challenge(std::ostringstream& transcript, const Zn& ring,
                            std::string_view label, unsigned excluded_negatives) {
    // Rejection sampling gives a uniform scalar in the specified domain.
    // For alpha, exclude all public poles -j, including zero.
    transcript << '/' << label << '/';
    const auto upper = ring.modulus - BigInt(excluded_negatives);
    if (upper.get_bit_length() != 256) {
        throw std::invalid_argument("expected the P-256 scalar field");
    }
    auto digest = hash_to_bigint(transcript.str());
    while (digest.is_zero() || digest >= upper) {
        transcript << '/';
        digest = hash_to_bigint(transcript.str());
    }
    const ZnElement result(ring, digest);
    transcript << result;
    return result;
}

std::istream& detail::read_point(std::istream& is, ECPoint& point) {
    if (!point.group_ctx || !point.pt_ptr) {
        is.setstate(std::ios::failbit);
        return is;
    }
    std::vector<std::uint8_t> bytes(point.group_ctx->get_point_byte_len());
    const auto size = static_cast<std::streamsize>(bytes.size());
    if (!is.read(reinterpret_cast<char*>(bytes.data()), size)) return is;
    try {
        point.from_bytes(bytes.data());
        if (point.to_bytes() != bytes) is.setstate(std::ios::failbit);
    } catch (const CryptoException&) {
        is.setstate(std::ios::failbit);
    }
    return is;
}

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    if (proof.x.size() != proof.r.size() || proof.l.empty() || proof.n.empty()) {
        os.setstate(std::ios::failbit);
        return os;
    }
    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        os << proof.x[i] << proof.r[i];
    }
    for (const auto* v : {&proof.l, &proof.n}) {
        for (const auto& x : *v) {
            if (!x.ring_ctx || !valid_scalar(x, x.ring_ctx)) {
                os.setstate(std::ios::failbit);
                return os;
            }
            os << x;
        }
    }
    return os;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    if (proof.x.size() != proof.r.size() || proof.l.empty() || proof.n.empty()) {
        is.setstate(std::ios::failbit);
        return is;
    }
    for (std::size_t i = 0; is && i < proof.x.size(); ++i) {
        if (!detail::read_point(is, proof.x[i]) || !detail::read_point(is, proof.r[i])) return is;
    }
    for (auto* v : {&proof.l, &proof.n}) {
        for (auto& x : *v) {
            if (!x.ring_ctx) is.setstate(std::ios::failbit);
            if (!is || !(is >> x)) return is;
        }
    }
    return is;
}

Proof detail::prove_embedded(const PublicParameters& pp,
                             const ScalarVector& c, const ZnElement& rho,
                             Witness witness, std::string_view parent_context) {
    if (witness.n.empty() || witness.n.size() > pp.vector_g.size() ||
        witness.l.empty() || witness.l.size() != pp.vector_h.size() ||
        c.size() != witness.l.size() || !pp.ring_ctx || !valid_scalar(rho, pp.ring_ctx.get()) ||
        rho.value.is_zero()) {
        throw std::invalid_argument("invalid norm linear opening");
    }

    std::ostringstream transcript;
    transcript << parent_context;
    const auto one = pp.ring_ctx->get_one();
    Basis g{pp.vector_g, witness.n.size(), {one}, {}};
    Basis h{pp.vector_h, witness.l.size(), {one}, {}};
    auto coefficients = c;
    auto root = rho;
    auto inverse = rho.inv();
    Proof proof = detail::initialize_proof(pp, witness.n.size());

    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        auto [x, r] = round_commitments(pp.u, g, h, witness, coefficients, root, inverse);
        transcript << x << r;
        proof.x[i] = std::move(x);
        proof.r[i] = std::move(r);
        const auto gamma = challenge(transcript, *pp.ring_ctx, "gamma");

        // G' = rho*G_even + gamma*G_odd. Its opening uses the inverse
        // factor on n_even. The linear coordinates have unit weight.
        fold(witness.n, inverse, gamma);
        fold(witness.l, one, gamma);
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
    if (p_n.empty() || p_n.size() > pp.vector_g.size() || c.empty() ||
        c.size() != pp.vector_h.size() || points.size() != scalars.size() ||
        !valid_proof(pp, p_n.size(), proof)) {
        return false;
    }

    std::ostringstream transcript;
    transcript << parent_context;
    const auto one = pp.ring_ctx->get_one();
    ScalarVector g_weights{one}, h_weights{one};
    auto root = rho;
    points.reserve(points.size() + 2 * proof.x.size() + c.size() + p_n.size() + 1);
    scalars.reserve(points.capacity());

    // Each fold adds gamma*X + (gamma^2 - 1)*R to C. Expand the
    // generator coefficients on the original basis as in Eq. (26).
    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        transcript << proof.x[i] << proof.r[i];
        const auto gamma = challenge(transcript, *pp.ring_ctx, "gamma");
        points.push_back(&proof.x[i]);
        scalars.push_back(gamma);
        points.push_back(&proof.r[i]);
        scalars.push_back(gamma * gamma - one);
        extend(g_weights, root, gamma);
        extend(h_weights, one, gamma);
        root *= root;
    }

    // Subtract the opening of the final commitment. The folded linear
    // term uses the same factors as H. The final weight is root^2.
    const auto width = g_weights.size();
    const auto mu = root * root;
    auto weight = mu;
    auto sigma = pp.ring_ctx->get_zero();
    for (const auto& x : proof.n) {
        sigma += weight * x * x;
        weight *= mu;
    }
    for (std::size_t i = 0; i < c.size(); ++i) {
        const auto x = proof.l[i / width] * h_weights[i % width];
        sigma += c[i] * x;
        points.push_back(&pp.vector_h[i]);
        scalars.push_back(-x);
    }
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
    if (!valid_statement(pp, statement)) return false;
    const auto zero = pp.ring_ctx->get_zero();
    return detail::verify_embedded(pp, statement.c, statement.rho, zero,
                                   ScalarVector(pp.vector_g.size(), zero),
                                   {&statement.commitment}, {pp.ring_ctx->get_one()},
                                   proof, statement_context(pp, statement, context));
}

} // namespace taihang::zkp::range_proofs::norm_linear
