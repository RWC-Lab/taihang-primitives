/****************************************************************************
 * @file      multi_exponentiation_proof.cpp
 * @brief     Logarithmic-size multi-exponentiation argument.
 *****************************************************************************/

#include <taihang/zkp/sigma_protocols/multi_exponentiation_proof.hpp>

#include <openssl/obj_mac.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <ios>
#include <istream>
#include <locale>
#include <ostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>

#include <taihang/utility/arithmetic.hpp>

namespace taihang::zkp::nizk::multi_exponentiation {
namespace {

using detail::derive_generator;
using detail::folding_rounds;
using detail::require;

using taihang::arithmetic::is_pow2;
using ScalarVector = std::vector<ZnElement>;

std::ostringstream initial_transcript(const PublicParameters& pp,
                                      const Statement& statement,
                                      std::string_view context) {
    std::ostringstream out;
    out.imbue(std::locale::classic());
    out << "taihang/multi-exponentiation/v1/" << pp.curve_id << '/' << pp.vector_length
        << '/' << context.size() << '/' << context << statement.g;
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        out << pp.g[i];
    }
    return out;
}

} // namespace

PublicParameters setup(int curve_id, std::size_t vector_length) {
    require(is_pow2(vector_length),
            "multi-exponentiation length must be a positive power of two");

    PublicParameters pp;
    pp.curve_id = curve_id;
    pp.vector_length = vector_length;
    pp.rounds = folding_rounds(vector_length);
    pp.group_ctx = std::make_shared<ECGroup>(curve_id);
    pp.ring_ctx = std::make_shared<Zn>(pp.group_ctx->order);
    pp.g = std::vector<ECPoint>(vector_length, ECPoint(pp.group_ctx));

    // Derive each generator from the curve and its index in the public basis.
    for (std::size_t i = 0; i < vector_length; ++i) {
        pp.g[i] = derive_generator(
            "taihang/multi-exponentiation/g/" + std::to_string(i),
            *pp.group_ctx);
    }

    return pp;
}

PublicParameters setup(const std::shared_ptr<ECGroup>& group_ctx,
                       const std::shared_ptr<Zn>& ring_ctx,
                       const std::vector<ECPoint>& generators) {
    require(group_ctx != nullptr && ring_ctx != nullptr,
            "multi-exponentiation contexts cannot be null");
    require(ring_ctx->modulus == group_ctx->order,
            "multi-exponentiation scalar modulus mismatch");
    require(is_pow2(generators.size()),
            "multi-exponentiation length must be a positive power of two");
    for (const ECPoint& generator : generators) {
        require(generator.group_ctx == group_ctx.get(),
                "multi-exponentiation generator context mismatch");
    }

    PublicParameters pp;
    pp.curve_id = group_ctx->curve_id;
    pp.vector_length = generators.size();
    pp.rounds = folding_rounds(pp.vector_length);
    pp.group_ctx = group_ctx;
    pp.ring_ctx = ring_ctx;
    pp.g = generators;
    return pp;
}

Proof initialize_proof(const PublicParameters& pp) {
    return {std::vector<ECPoint>(pp.rounds, ECPoint(pp.group_ctx)),
            std::vector<ECPoint>(pp.rounds, ECPoint(pp.group_ctx)),
            ZnElement(pp.ring_ctx)};
}

bool Proof::operator==(const Proof& other) const {
    return left == other.left && right == other.right && a == other.a;
}

std::ostream& operator<<(std::ostream& os, const Proof& proof) {
    return detail::write_point_vectors(os, {proof.left, proof.right}) << proof.a;
}

std::istream& operator>>(std::istream& is, Proof& proof) {
    if (detail::read_point_vectors(is, {proof.left, proof.right})) {
        is >> proof.a;
    }
    return is;
}

Proof prove(const PublicParameters& pp,
            const Statement& statement,
            const Witness& witness,
            std::string_view context) {
    const std::size_t rounds =
        folding_rounds(pp.vector_length);
    require(is_pow2(pp.vector_length) &&
            pp.g.size() == pp.vector_length &&
            pp.rounds == rounds,
            "multi-exponentiation parameter dimensions mismatch");
    require(witness.a.size() == pp.vector_length,
            "multi-exponentiation witness length mismatch");

    const ZnElement zero = pp.ring_ctx->get_zero();
    const ZnElement one = pp.ring_ctx->get_one();
    Proof proof{
        std::vector<ECPoint>(pp.rounds, ECPoint(pp.group_ctx)),
        std::vector<ECPoint>(pp.rounds, ECPoint(pp.group_ctx)),
        ZnElement(pp.ring_ctx)
    };

    // Work on copies of the basis and the opening.
    // The verifier later expands the folded generator on the original basis.
    std::vector<ECPoint> current_g = pp.g;
    ScalarVector current_a = witness.a;

    auto transcript = initial_transcript(pp, statement, context);

    // For a single generator there are no cross terms.
    // The opening is already the final scalar.
    for (std::size_t round = 0; round < pp.rounds; ++round) {
        const std::size_t half = current_g.size() / 2;
        std::vector<const ECPoint*> points(half, nullptr);
        ScalarVector scalars(half, zero);

        // The two cross terms are L = <g_L, a_R> and R = <g_R, a_L>.
        for (std::size_t i = 0; i < half; ++i) {
            points[i] = &current_g[i];
            scalars[i] = current_a[half + i];
        }
        proof.left[round] = ec_point_msm(points, scalars);
        for (std::size_t i = 0; i < half; ++i) {
            points[i] = &current_g[half + i];
            scalars[i] = current_a[i];
        }
        proof.right[round] = ec_point_msm(points, scalars);

        transcript << proof.left[round] << proof.right[round];
        const ZnElement x = detail::nonzero_challenge(transcript.str(), *pp.ring_ctx);

        // Expanding the folded relation gives
        //
        //   <x*g_L + g_R, a_L + x*a_R> = x*G + x^2*L + R.
        //
        // Both vectors now have half their original length.
        std::vector<ECPoint> next_g(half, ECPoint(pp.group_ctx));
        ScalarVector next_a(half, zero);
        for (std::size_t i = 0; i < half; ++i) {
            next_g[i] = ec_point_msm(
                current_g[i], x, current_g[half + i], one);
            next_a[i] = current_a[i] + x * current_a[half + i];
        }
        current_g = std::move(next_g);
        current_a = std::move(next_a);
    }
    // Only the final scalar is transmitted after the L/R pairs.
    proof.a = current_a[0];
    return proof;
}

bool verify(const PublicParameters& pp,
            const Statement& statement,
            const Proof& proof,
            std::string_view context) {
    const detail::ProofContext ctx{pp.group_ctx.get(), pp.ring_ctx.get()};
    if (!is_pow2(pp.vector_length) || pp.g.size() != pp.vector_length ||
        pp.rounds != folding_rounds(pp.vector_length) ||
        proof.left.size() != pp.rounds || proof.right.size() != pp.rounds ||
        !ctx.point(statement.g) || !ctx.scalar(proof.a) ||
        !ctx.points(proof.left) || !ctx.points(proof.right)) {
        return false;
    }

    auto transcript = initial_transcript(pp, statement, context);

    // Reconstruct the coefficients of the original generators in the final folded basis.
    const ZnElement one = pp.ring_ctx->get_one();
    ScalarVector challenges(pp.rounds, one);
    ScalarVector weights(1, one);
    for (std::size_t round = 0; round < pp.rounds; ++round) {
        transcript << proof.left[round] << proof.right[round];
        const ZnElement x = detail::nonzero_challenge(transcript.str(), *pp.ring_ctx);
        challenges[round] = x;

        // The left half acquires a factor x and the right half retains its coefficient.
        // Expand in reverse order to avoid overwriting an input coefficient.
        const std::size_t previous = weights.size();
        weights.resize(2 * previous, one);
        for (std::size_t i = previous; i > 0; --i) {
            weights[2 * i - 1] = weights[i - 1];
            weights[2 * i - 2] = weights[i - 1] * x;
        }
    }

    // Each subsequent round multiplies the current point by its challenge.
    // Thus the coefficient of R_r is the product of the challenges after round r,
    // and that of L_r has the additional factor x_r^2.
    ScalarVector suffix(pp.rounds + 1, one);
    for (std::size_t round = pp.rounds; round > 0; --round) {
        suffix[round - 1] = suffix[round] * challenges[round - 1];
    }

    // Move G and all L/R terms to the left and check the resulting group equation with one MSM.
    std::vector<const ECPoint*> points(pp.vector_length + 2 * pp.rounds + 1,
                                       nullptr);
    ScalarVector scalars(points.size(), pp.ring_ctx->get_zero());
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        points[i] = &pp.g[i];
        scalars[i] = weights[i] * proof.a;
    }
    for (std::size_t round = 0; round < pp.rounds; ++round) {
        points[pp.vector_length + 2 * round] = &proof.left[round];
        scalars[pp.vector_length + 2 * round] =
            -challenges[round] * challenges[round] * suffix[round + 1];
        points[pp.vector_length + 2 * round + 1] = &proof.right[round];
        scalars[pp.vector_length + 2 * round + 1] = -suffix[round + 1];
    }
    points.back() = &statement.g;
    scalars.back() = -suffix[0];
    return ec_point_msm(points, scalars).is_at_infinity();
}

namespace detail {

namespace {

// Encode the least significant byte first, independently of the host byte order.
std::array<char, 8> encode_count(std::uint64_t count) {
    std::array<char, 8> bytes{};
    for (char& byte : bytes) {
        byte = static_cast<char>(count & 0xff);
        count >>= 8;
    }
    return bytes;
}

// One count describes all point vectors. Check every length before reading the first point.
bool same_length(const auto& vectors) {
    return vectors.size() != 0 &&
           std::all_of(vectors.begin(), vectors.end(), [&](const auto points) {
               return points.size() == vectors.begin()->size();
           });
}

} // namespace

void write_count(std::ostream& os, std::size_t count) {
    const auto bytes = encode_count(count);
    os.write(bytes.data(), bytes.size());
}

bool read_count(std::istream& is, std::size_t expected) {
    // The proof dimensions are public. No allocation depends on the encoded count.
    std::array<char, 8> bytes{};
    if (!is.read(bytes.data(), bytes.size()) || bytes != encode_count(expected)) {
        is.setstate(std::ios::failbit);
        return false;
    }
    return true;
}

std::ostream& write_point_vectors(std::ostream& os,
                                  std::initializer_list<std::span<const ECPoint>> vectors) {
    if (!same_length(vectors)) {
        os.setstate(std::ios::failbit);
        return os;
    }
    write_count(os, vectors.begin()->size());
    for (const auto points : vectors) {
        for (const ECPoint& point : points) {
            os << point;
        }
    }
    return os;
}

std::istream& read_point_vectors(std::istream& is,
                                 std::initializer_list<std::span<ECPoint>> vectors) {
    if (!same_length(vectors)) {
        is.setstate(std::ios::failbit);
        return is;
    }
    if (!read_count(is, vectors.begin()->size())) {
        return is;
    }
    for (const auto points : vectors) {
        for (ECPoint& point : points) {
            if (!(is >> point)) {
                return is;
            }
        }
    }
    return is;
}

// Check the actual group and ring contexts before combining inputs from several proofs.
// A scalar must also lie in [0, q).
bool ProofContext::point(const ECPoint& p) const {
    return group && p.group_ctx == group && p.pt_ptr && p.is_on_curve();
}

bool ProofContext::scalar(const ZnElement& x) const {
    return ring && x.ring_ctx == ring && x.value.bn_ptr &&
           x.value.is_non_negative() && x.value < ring->modulus;
}

bool ProofContext::points(const std::vector<ECPoint>& v) const {
    return std::all_of(v.begin(), v.end(), [this](const ECPoint& p) { return point(p); });
}

bool ProofContext::scalars(const std::vector<ZnElement>& v) const {
    return std::all_of(v.begin(), v.end(), [this](const ZnElement& x) { return scalar(x); });
}

void require(bool condition, const char* message) {
    if (!condition) {
        throw std::invalid_argument(message);
    }
}

// Compute <g, a> + <h, b> + u*r in one MSM.
// The caller supplies matching lengths for each pair of vectors.
ECPoint commit_vectors(const std::vector<ECPoint>& g,
                       const std::vector<ECPoint>& h,
                       const ECPoint& u,
                       const std::vector<ZnElement>& a,
                       const std::vector<ZnElement>& b,
                       const ZnElement& r) {
    std::vector<const ECPoint*> points(g.size() + h.size() + 1, nullptr);
    std::vector<ZnElement> scalars = a;
    scalars.insert(scalars.end(), b.begin(), b.end());
    scalars.push_back(r);
    for (std::size_t i = 0; i < g.size(); ++i) {
        points[i] = &g[i];
    }
    for (std::size_t i = 0; i < h.size(); ++i) {
        points[g.size() + i] = &h[i];
    }
    points.back() = &u;
    return ec_point_msm(points, scalars);
}

// The single-vector commitment uses the same convention, with u*r last.
ECPoint commit_vector(const std::vector<ECPoint>& g,
                      const ECPoint& u,
                      const std::vector<ZnElement>& a,
                      const ZnElement& r) {
    std::vector<const ECPoint*> points(g.size() + 1, nullptr);
    std::vector<ZnElement> scalars = a;
    for (std::size_t i = 0; i < g.size(); ++i) {
        points[i] = &g[i];
    }
    points.back() = &u;
    scalars.push_back(r);
    return ec_point_msm(points, scalars);
}

ECPoint derive_generator(const std::string& label, const ECGroup& group) {
    static const std::string kP256Dst =
        "TAIHANG-PROTOCOLS-V01-P256_XMD:SHA-256_SSWU_RO_";

    if (group.curve_id == NID_X9_62_prime256v1) {
        return hash_to_curve_standard(label, kP256Dst, group);
    }
    return hash_to_curve_fast(label, group);
}

// The entry at index i is base^i, including the constant term at index zero.
std::vector<ZnElement> powers(std::size_t length, const ZnElement& base) {
    std::vector<ZnElement> result(length, base.ring_ctx->get_one());
    for (std::size_t i = 1; i < length; ++i) {
        result[i] = result[i - 1] * base;
    }
    return result;
}

std::size_t folding_rounds(std::size_t vector_length) {
    std::size_t rounds = 0;
    for (std::size_t n = vector_length; n > 1; n /= 2) {
        ++rounds;
    }
    return rounds;
}

// Both vectors must have the same positive length and use the same scalar field.
ZnElement dot(const std::vector<ZnElement>& a, const std::vector<ZnElement>& b) {
    ZnElement result = a.front().ring_ctx->get_zero();
    for (std::size_t i = 0; i < a.size(); ++i) {
        result += a[i] * b[i];
    }
    return result;
}

// Some protocols use inverse powers of the challenge.
// For these transcripts a zero hash value is mapped to one.
ZnElement nonzero_challenge(const std::string& transcript, const Zn& ring) {
    const ZnElement result = hash_to_zn(transcript, ring);
    return result.value.is_zero() ? ring.get_one() : result;
}

} // namespace detail

} // namespace taihang::zkp::nizk::multi_exponentiation
