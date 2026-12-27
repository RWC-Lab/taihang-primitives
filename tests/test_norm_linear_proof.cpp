#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <cstdint>
#include <limits>
#include <locale>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include <taihang/zkp/range_proofs/norm_linear_proof.hpp>

namespace {

using namespace taihang;
namespace nl = taihang::zkp::range_proofs::norm_linear;

constexpr int kCurve = NID_X9_62_prime256v1;
using ScalarVector = std::vector<ZnElement>;

ScalarVector sequence(const Zn& ring, std::size_t length, std::uint64_t start) {
    ScalarVector v;
    for (std::size_t i = 0; i < length; ++i) {
        v.emplace_back(ring, BigInt(start + i));
    }
    return v;
}

// Evaluate the relation directly on the current generators.
ECPoint commitment(const nl::PublicParameters& pp, const nl::Witness& w,
                   const ScalarVector& c, const ZnElement& rho) {
    auto sigma = pp.ring_ctx->get_zero();
    auto result = pp.group_ctx->get_infinity();
    for (std::size_t i = 0; i < w.l.size(); ++i) {
        sigma += c[i] * w.l[i];
        result.add_inplace(pp.vector_h[i] * w.l[i]);
    }
    for (std::size_t i = 0; i < w.n.size(); ++i) {
        sigma += rho.pow(BigInt(2 * (i + 1))) * w.n[i] * w.n[i];
        result.add_inplace(pp.vector_g[i] * w.n[i]);
    }
    return result + pp.u * sigma;
}

template <typename T>
std::vector<T> fold_pairs(const std::vector<T>& input, const ZnElement& even,
                          const ZnElement& odd) {
    std::vector<T> output;
    for (std::size_t i = 0; i < input.size(); i += 2) {
        auto term = input[i] * even;
        if (i + 1 < input.size()) {
            term = term + input[i + 1] * odd;
        }
        output.push_back(std::move(term));
    }
    return output;
}

// Reconstruct every intermediate commitment in Eq. (23).
// The verifier under test expands the final opening directly on the original basis.
void check_rounds(nl::PublicParameters pp, nl::Statement st, nl::Witness w,
                  const nl::Proof& proof, std::string_view context) {
    std::ostringstream transcript;
    transcript.imbue(std::locale::classic());
    transcript << "taihang/norm-linear/v1/P-256/" << w.n.size() << '/'
               << w.l.size() << '/' << context.size() << '/' << context << pp.u;
    for (const auto& p : pp.vector_g) {
        transcript << p;
    }
    for (const auto& p : pp.vector_h) {
        transcript << p;
    }
    transcript << st.commitment << st.rho;
    for (const auto& x : st.c) {
        transcript << x;
    }
    const auto one = pp.ring_ctx->get_one();
    for (std::size_t i = 0; i < proof.x.size(); ++i) {
        ASSERT_GE(w.n.size() + w.l.size(), 6u);
        transcript << proof.x[i] << proof.r[i];
        const auto gamma = nl::detail::challenge(transcript, *pp.ring_ctx, "gamma");
        // Apply rho to the even generators and its inverse to the even witness entries.
        // The linear part uses unit factors on both sides.
        pp.vector_g = fold_pairs(pp.vector_g, st.rho, gamma);
        pp.vector_h = fold_pairs(pp.vector_h, one, gamma);
        st.c = fold_pairs(st.c, one, gamma);
        w.l = fold_pairs(w.l, one, gamma);
        w.n = fold_pairs(w.n, st.rho.inv(), gamma);
        st.rho *= st.rho;

        // Compare the commitment obtained from the two messages
        // with a direct evaluation on the reduced bases after every round.
        st.commitment = st.commitment + proof.x[i] * gamma + proof.r[i] * (gamma * gamma - one);
        ASSERT_EQ(commitment(pp, w, st.c, st.rho), st.commitment) << "round " << i;
    }
    EXPECT_LT(w.n.size() + w.l.size(), 6u);
    EXPECT_EQ(w.n, proof.n);
    EXPECT_EQ(w.l, proof.l);
}

class NormLinearProofTest : public ::testing::Test {
protected:
    nl::PublicParameters pp = nl::setup(kCurve, 16, 8);
    nl::Witness witness{sequence(*pp.ring_ctx, 8, 3), sequence(*pp.ring_ctx, 16, 17)};
    ScalarVector c = sequence(*pp.ring_ctx, 8, 1);
    ZnElement rho{pp.ring_ctx, BigInt(7)};
    nl::Statement st{commitment(pp, witness, c, rho), c, rho};
};

TEST_F(NormLinearProofTest, IncrementalChallengesMatchTheCompleteTranscript) {
    std::ostringstream full, incremental;
    const std::string context("parent\0context", 14);
    full << context << st.commitment;
    incremental << context << st.commitment;
    nl::detail::Transcript transcript(incremental, *pp.ring_ctx);

    // Grow the transcript across several buffer sizes. Each challenge includes
    // the previous response as well as the next label and commitments.
    for (const auto* label : {"alpha", "rho", "lambda", "beta", "delta", "tau", "gamma"}) {
        const std::string block(1 + full.view().size(), '\0');
        full << block << pp.u;
        incremental << block << pp.u;
        const auto excluded = std::string_view(label) == "alpha" ? 15u : 0u;
        const auto expected = nl::detail::challenge(full, *pp.ring_ctx, label, excluded);
        ASSERT_EQ(transcript.challenge(label, excluded), expected);
        EXPECT_EQ(incremental.view(), full.view());
    }
}

TEST_F(NormLinearProofTest, FoldsTheRangeProofOpeningInThreeRounds) {
    const auto proof = nl::prove(pp, st, witness, "norm-test");
    ASSERT_EQ(proof.x.size(), 3u);
    ASSERT_EQ(proof.r.size(), 3u);
    EXPECT_EQ(proof.l.size(), 1u);
    EXPECT_EQ(proof.n.size(), 2u);
    check_rounds(pp, st, witness, proof, "norm-test");
    EXPECT_TRUE(nl::verify(pp, st, proof, "norm-test"));
    EXPECT_FALSE(nl::verify(pp, st, proof, "other"));
}

TEST(NormLinearStandaloneTest, PadsTheTwoVectorsIndependently) {
    // Length pairs (2, 3) and (3, 3) are on opposite sides of the stopping rule.
    // The asymmetric cases exercise a missing odd coordinate on just one side.
    for (const auto& [n, l] : std::vector<std::pair<std::size_t, std::size_t>>{
             {1, 1}, {2, 3}, {3, 3}, {1, 5}, {7, 2}, {3, 19}, {31, 9},
             {65, 1}, {1, 67}, {127, 19}, {256, 8}}) {
        SCOPED_TRACE(::testing::Message() << n << ", " << l);
        const auto pp = nl::setup(kCurve, n, l);
        const nl::Witness w{sequence(*pp.ring_ctx, l, 2), sequence(*pp.ring_ctx, n, 4)};
        const auto c = sequence(*pp.ring_ctx, l, 5);
        const ZnElement rho(pp.ring_ctx, BigInt(13));
        const nl::Statement st{commitment(pp, w, c, rho), c, rho};
        const auto proof = nl::prove(pp, st, w);
        ASSERT_TRUE(nl::verify(pp, st, proof));
        check_rounds(pp, st, w, proof, "");
    }
}

TEST_F(NormLinearProofTest, AcceptsZeroOpeningAndUnitWeight) {
    const auto zero = pp.ring_ctx->get_zero();
    witness = {ScalarVector(8, zero), ScalarVector(16, zero)};
    st.rho = pp.ring_ctx->get_one();
    st.commitment = pp.group_ctx->get_infinity();
    const auto proof = nl::prove(pp, st, witness);
    EXPECT_TRUE(nl::verify(pp, st, proof));
    std::stringstream bytes;
    bytes << proof;
    auto decoded = nl::initialize_proof(pp);
    ASSERT_TRUE(bytes >> decoded);
    EXPECT_EQ(proof, decoded);
}

TEST_F(NormLinearProofTest, RejectsChangesToOpeningAndStatement) {
    const auto one = pp.ring_ctx->get_one();
    const auto proof = nl::prove(pp, st, witness);
    auto changed = st;
    changed.c[1] += one;
    EXPECT_FALSE(nl::verify(pp, changed, proof));
    changed = st;
    changed.rho += one;
    EXPECT_FALSE(nl::verify(pp, changed, proof));
    changed = st;
    changed.commitment.add_inplace(pp.u);
    EXPECT_FALSE(nl::verify(pp, changed, proof));
    witness.n.back() += one;
    EXPECT_FALSE(nl::verify(pp, st, nl::prove(pp, st, witness)));
}

TEST_F(NormLinearProofTest, RejectsChangesToEveryRoundAndFinalCoordinate) {
    const auto proof = nl::prove(pp, st, witness);
    for (auto member : {&nl::Proof::x, &nl::Proof::r}) {
        for (std::size_t i = 0; i < (proof.*member).size(); ++i) {
            auto changed = proof;
            (changed.*member)[i].add_inplace(pp.u);
            EXPECT_FALSE(nl::verify(pp, st, changed));
        }
        auto changed = proof;
        (changed.*member).pop_back();
        EXPECT_FALSE(nl::verify(pp, st, changed));
    }

    // A final opening may contain several scalars.
    // Check all of them, including any last coordinate left by an odd-length fold.
    for (auto member : {&nl::Proof::l, &nl::Proof::n}) {
        for (std::size_t i = 0; i < (proof.*member).size(); ++i) {
            auto changed = proof;
            (changed.*member)[i] += pp.ring_ctx->get_one();
            EXPECT_FALSE(nl::verify(pp, st, changed));
        }
        auto changed = proof;
        (changed.*member).pop_back();
        EXPECT_FALSE(nl::verify(pp, st, changed));
    }
}

TEST_F(NormLinearProofTest, RejectsInvalidDimensionsAndContexts) {
    EXPECT_THROW(nl::setup(kCurve, 0, 1), std::invalid_argument);
    EXPECT_THROW(nl::setup(kCurve, 1, 0), std::invalid_argument);
    EXPECT_THROW(nl::setup(kCurve, 1, std::numeric_limits<std::size_t>::max()),
                 std::invalid_argument);
    EXPECT_THROW(nl::setup(NID_secp256k1, 16, 8), std::invalid_argument);
    auto proof = nl::prove(pp, st, witness);
    const auto other = nl::setup(kCurve, 16, 8);
    proof.l[0] = other.ring_ctx->get_one();
    EXPECT_FALSE(nl::verify(pp, st, proof));
    witness.n.pop_back();
    EXPECT_THROW(nl::prove(pp, st, witness), std::invalid_argument);
    st.rho = pp.ring_ctx->get_zero();
    EXPECT_FALSE(nl::verify(pp, st, proof));
    EXPECT_THROW(nl::prove(pp, st, witness), std::invalid_argument);
}

TEST_F(NormLinearProofTest, ChecksTheInputsOfTheEmbeddedArgument) {
    const auto proof = nl::detail::prove_embedded(pp, c, rho, witness, "parent");
    const auto zero = pp.ring_ctx->get_zero();
    const auto one = pp.ring_ctx->get_one();

    // With zero public offsets and a single point of coefficient one,
    // the embedded equation reduces to a direct commitment to the witness.
    ScalarVector offsets(pp.vector_g.size(), zero);
    const auto verify = [&](const ECPoint* point, const ZnElement& weight) {
        return nl::detail::verify_embedded(pp, c, weight, zero, offsets, {point}, {one},
                                           proof, "parent");
    };
    ASSERT_TRUE(verify(&st.commitment, rho));
    EXPECT_FALSE(verify(nullptr, rho));
    EXPECT_FALSE(verify(&st.commitment, zero));
    const auto other = nl::setup(kCurve, 16, 8);
    EXPECT_FALSE(verify(&other.u, rho));
    offsets.back() = other.ring_ctx->get_one();
    EXPECT_FALSE(verify(&st.commitment, rho));
    witness.n.back() = other.ring_ctx->get_one();
    EXPECT_THROW(nl::detail::prove_embedded(pp, c, rho, witness, "parent"),
                 std::invalid_argument);
}

TEST_F(NormLinearProofTest, SerializationRoundTripAndTruncation) {
    const auto proof = nl::prove(pp, st, witness);
    std::ostringstream os;
    os << proof;
    const auto bytes = os.str();
    EXPECT_EQ(bytes.size(), 6 * pp.group_ctx->get_point_byte_len() +
                            3 * pp.ring_ctx->element_byte_len);
    auto decoded = nl::initialize_proof(pp);
    std::istringstream input(bytes);
    ASSERT_TRUE(input >> decoded);
    EXPECT_EQ(proof, decoded);
    EXPECT_TRUE(nl::verify(pp, st, decoded));
    const auto previous = nl::initialize_proof(pp);
    decoded = previous;
    for (std::size_t length = 0; length < bytes.size(); ++length) {
        std::istringstream truncated(bytes.substr(0, length));
        ASSERT_FALSE(truncated >> decoded);
        ASSERT_EQ(decoded, previous) << "prefix length " << length;
    }
    nl::Proof empty;
    std::istringstream uninitialized(bytes);
    EXPECT_FALSE(uninitialized >> empty);
}

} // namespace
