#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <cstdint>
#include <sstream>
#include <stdexcept>

#include <taihang/zkp/k_out_of_n_protocols/homogeneous_1oon_range_proof.hpp>
#include <taihang/zkp/sigma_protocols/fixed_weight_binary_vector_proof.hpp>

namespace {

using namespace taihang;
namespace binary = zkp::nizk::fixed_weight_binary_vector;
namespace protocol = zkp::koon::homogeneous_1oon_range;

TEST(Homogeneous1oonRangeProofStandaloneTest, ChecksBothSelectorSetupPaths) {
    constexpr int curve = NID_X9_62_prime256v1;
    // With n = 1 the bit proof is defined but there are no index bits.
    const auto singleton = binary::setup(curve, 1);
    EXPECT_THROW(protocol::setup(curve, 1, 8), std::invalid_argument);
    EXPECT_THROW(protocol::setup(singleton, 8), std::invalid_argument);
    auto selector = binary::setup(curve, 2);
    selector.vector_h.pop_back();
    EXPECT_THROW(protocol::setup(selector, 8), std::invalid_argument);
    selector = binary::setup(curve, 2);
    ++selector.rounds;
    EXPECT_THROW(protocol::setup(selector, 8), std::invalid_argument);
}

TEST(Homogeneous1oonRangeProofStandaloneTest, ChecksTheWholeReusedBasis) {
    const auto selector = binary::setup(NID_X9_62_prime256v1, 4);
    const auto other = binary::setup(NID_X9_62_prime256v1, 4);
    auto mixed = selector;
    mixed.vector_h[2] = other.vector_h[2];
    EXPECT_THROW(protocol::setup(mixed, 8), std::invalid_argument);
    // The coefficient of H[2] is zero at index 2. The generator must still be valid.
    EXPECT_THROW(binary::commit_selector(mixed, 2), std::invalid_argument);

    auto missing = selector;
    missing.vector_g[1] = selector.group_ctx->get_infinity();
    EXPECT_THROW(protocol::setup(missing, 8), std::invalid_argument);
}

TEST(Homogeneous1oonRangeProofStandaloneTest, ReusesTwoPositionSelector) {
    const auto selector = binary::setup(NID_X9_62_prime256v1, 2);
    const auto pp = protocol::setup(selector, 8, protocol::Interval::Positive);
    const auto [s, opening] = binary::commit_selector(selector, 0);
    const auto one = selector.ring_ctx->get_one();
    const protocol::Statement statement{{selector.g + selector.h, selector.h}, s};
    const auto proof = protocol::prove(pp, statement, {opening, one, one});
    auto decoded = protocol::initialize_proof(pp);
    std::stringstream stream;
    ASSERT_TRUE((stream << proof) && (stream >> decoded));
    EXPECT_TRUE(protocol::verify(pp, statement, decoded));
}

class Homogeneous1oonRangeProofTest : public ::testing::Test {
protected:
    Homogeneous1oonRangeProofTest()
        : pp(protocol::setup(NID_X9_62_prime256v1, 8, 8, protocol::Interval::Positive)),
          statement{pp.selector.vector_g, {ECPoint(pp.selector.group_ctx)}}, witness{} {
        const auto pair = binary::commit_selector(pp.selector, 6);
        statement.selector = pair.first;
        witness.opening = pair.second;
        set_value(17);
    }

    // Keep the opening of S fixed and replace only the value commitment at the selected position.
    void set_value(std::uint64_t amount) {
        const auto& sp = pp.selector;
        witness.value = ZnElement(sp.ring_ctx, BigInt(amount));
        witness.randomness = sp.ring_ctx->gen_random();
        statement.commitments[witness.opening.index] =
            ec_point_msm(sp.g, witness.randomness, sp.h, witness.value);
    }

    protocol::PublicParameters pp;
    protocol::Statement statement;
    protocol::Witness witness;
};

TEST_F(Homogeneous1oonRangeProofTest, PositiveAndNonnegativeBoundaries) {
    // For eight bits, bounding v excludes 256 and bounding v-1 excludes zero.
    for (const std::uint64_t amount : {0U, 1U, 255U, 256U}) {
        set_value(amount);
        const auto proof = protocol::prove(pp, statement, witness);
        EXPECT_EQ(protocol::verify(pp, statement, proof), amount > 0 && amount < 256);
    }
    pp.interval = protocol::Interval::Nonnegative;
    set_value(0);
    const auto proof = protocol::prove(pp, statement, witness);
    EXPECT_FALSE(proof.shifted);
    EXPECT_TRUE(protocol::verify(pp, statement, proof));
}

TEST_F(Homogeneous1oonRangeProofTest, RejectsDifferentIndexAndBlindings) {
    // Change S first, then its opening.
    // The latter still leaves the value commitment at the old index until set_value() is called.
    auto other = binary::commit_selector(pp.selector, 2);
    statement.selector = other.first;
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
    witness.opening = other.second;
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
    set_value(1);
    const auto valid = protocol::prove(pp, statement, witness);
    ASSERT_TRUE(protocol::verify(pp, statement, valid));

    // Even at the correct index a fresh blinding factor changes the public S.
    statement.selector = binary::commit_selector(pp.selector, 2).first;
    EXPECT_FALSE(protocol::verify(pp, statement, valid));
}

TEST_F(Homogeneous1oonRangeProofTest, BindsCorrectionsResponsesAndContext) {
    const auto valid = protocol::prove(pp, statement, witness, "a");
    ASSERT_TRUE(protocol::verify(pp, statement, valid, "a"));
    EXPECT_FALSE(protocol::verify(pp, statement, valid, "b"));
    auto proof = valid;
    proof.c_s[0] = proof.c_s[0] + pp.selector.u;
    proof.z_s += pp.selector.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "a"));
    proof = valid;
    proof.c_c.pop_back();
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "a"));
    proof = valid;
    proof.shifted->t += pp.selector.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "a"));
    proof.shifted.reset();
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "a"));
}

TEST_F(Homogeneous1oonRangeProofTest, RoundTripAndTruncation) {
    const auto valid = protocol::prove(pp, statement, witness);
    auto decoded = protocol::initialize_proof(pp);
    std::stringstream stream;
    stream << valid;
    ASSERT_TRUE(stream >> decoded);
    EXPECT_EQ(decoded, valid);
    EXPECT_TRUE(protocol::verify(pp, statement, decoded));
    std::istringstream truncated(stream.str().substr(0, stream.str().size() - 1));
    EXPECT_FALSE(truncated >> decoded);
}

TEST_F(Homogeneous1oonRangeProofTest, BulletproofsPlusPlusChecksBothIntervals) {
    const auto positive = protocol::setup_bp_plus_plus(
        pp.selector, 8, protocol::Interval::Positive);
    const auto nonnegative = protocol::setup_bp_plus_plus(pp.selector, 8);
    for (const auto amount : {1U, 255U}) {
        set_value(amount);
        const auto proof = protocol::prove(positive, statement, witness, "payment");
        EXPECT_TRUE(protocol::verify(positive, statement, proof, "payment"));
        EXPECT_FALSE(protocol::verify(positive, statement, proof, "balance"));
        EXPECT_FALSE(protocol::verify(nonnegative, statement, proof, "payment"));
        auto decoded = protocol::initialize_proof(positive);
        std::stringstream wire;
        ASSERT_TRUE((wire << proof) && (wire >> decoded));
        EXPECT_EQ(decoded, proof);
        EXPECT_TRUE(protocol::verify(positive, statement, decoded, "payment"));
        EXPECT_EQ(wire.peek(), std::char_traits<char>::eof());
        std::istringstream truncated(wire.str().substr(0, wire.view().size() - 1));
        EXPECT_FALSE(truncated >> decoded);
    }
    // Zero fits in a single eight-bit row.
    // It cannot supply the second row for v-1 in a positive interval.
    set_value(0);
    EXPECT_THROW(protocol::prove(positive, statement, witness), std::invalid_argument);
    const auto proof = protocol::prove(nonnegative, statement, witness);
    EXPECT_TRUE(protocol::verify(nonnegative, statement, proof));
    set_value(256);
    EXPECT_THROW(protocol::prove(positive, statement, witness), std::invalid_argument);
    EXPECT_THROW(protocol::prove(nonnegative, statement, witness), std::invalid_argument);
}

TEST_F(Homogeneous1oonRangeProofTest, BulletproofsPlusPlusBindsIndexAndCorrections) {
    const auto params = protocol::setup_bp_plus_plus(pp.selector, 8, protocol::Interval::Positive);
    const auto valid = protocol::prove(params, statement, witness);
    auto proof = valid;
    proof.c_s[0] = proof.c_s[0] + pp.selector.u;
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    proof = valid;
    proof.c_c.pop_back();
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    proof = valid;
    proof.c_c.front().add_inplace(pp.selector.g);
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    proof = valid;
    proof.linear_binary.f.front() += pp.selector.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    auto other = statement;
    other.commitments[1].add_inplace(pp.selector.h);
    EXPECT_FALSE(protocol::verify(params, other, valid));
    proof = valid;
    proof.range = protocol::prove(params, statement, witness).range;
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    proof = valid;
    proof.z_s += pp.selector.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    witness.opening.index = 0;
    EXPECT_FALSE(protocol::verify(params, statement, protocol::prove(params, statement, witness)));
    statement.selector = binary::commit_selector(pp.selector, 1).first;
    EXPECT_FALSE(protocol::verify(params, statement, valid));
}

TEST(Homogeneous1oonRangeProofStandaloneTest, BulletproofsPlusPlusUsesTwoPositions) {
    const auto pp = protocol::setup_bp_plus_plus(NID_X9_62_prime256v1, 2, 4);
    const auto& sp = pp.selector;
    const auto [s, opening] = binary::commit_selector(sp, 0);
    const auto one = sp.ring_ctx->get_one();
    const protocol::Statement statement{{sp.g + sp.h, sp.h}, s};
    EXPECT_TRUE(protocol::verify(
        pp, statement, protocol::prove(pp, statement, {opening, one, one})));
    EXPECT_THROW(protocol::setup_bp_plus_plus(sp, 7), std::invalid_argument);
}

TEST_F(Homogeneous1oonRangeProofTest, BulletproofsPlusPlusChecksArithmeticContexts) {
    const auto bpp = protocol::setup_bp_plus_plus(pp.selector, 8, protocol::Interval::Positive);
    const auto proof = protocol::prove(bpp, statement, witness);
    const auto other = binary::setup(NID_X9_62_prime256v1, 8);
    auto mixed = proof;
    mixed.linear_binary.f[0] = ZnElement(other.ring_ctx, proof.linear_binary.f[0].value);
    EXPECT_FALSE(protocol::verify(bpp, statement, mixed));
    mixed = proof;
    mixed.c_c[0] = other.g;
    EXPECT_FALSE(protocol::verify(bpp, statement, mixed));
    witness.randomness = ZnElement(other.ring_ctx, witness.randomness.value);
    EXPECT_THROW(protocol::prove(bpp, statement, witness), std::invalid_argument);
    statement.commitments[2] = other.h;
    EXPECT_FALSE(protocol::verify(bpp, statement, proof));
}

TEST_F(Homogeneous1oonRangeProofTest, ChecksTheIndexBasisAndTheInterval) {
    const auto params = protocol::setup_bp_plus_plus(pp.selector, 8, protocol::Interval::Positive);
    const auto proof = protocol::prove(params, statement, witness);
    auto invalid = params;
    invalid.index.h = pp.selector.h;
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    EXPECT_THROW(protocol::prove(invalid, statement, witness), std::invalid_argument);
    invalid = params;
    invalid.interval = protocol::Interval::Nonnegative;
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    EXPECT_THROW(protocol::initialize_proof(invalid), std::invalid_argument);

    auto original = protocol::prove(pp, statement, witness);
    ASSERT_TRUE(original.shifted);
    original.shifted->t = ZnElement();
    EXPECT_FALSE(protocol::verify(pp, statement, original));
}

} // namespace
