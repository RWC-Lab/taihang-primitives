#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <cstdint>
#include <sstream>
#include <stdexcept>
#include <utility>

#include <taihang/zkp/k_out_of_n_protocols/heterogeneous_1oon_range_proof.hpp>
#include <taihang/zkp/sigma_protocols/fixed_weight_binary_vector_proof.hpp>

namespace {

using namespace taihang;
namespace binary = zkp::nizk::fixed_weight_binary_vector;
namespace protocol = zkp::koon::heterogeneous_1oon_range;

TEST(Heterogeneous1oonRangeProofStandaloneTest, ChecksBothSelectorSetupPaths) {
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

TEST(Heterogeneous1oonRangeProofStandaloneTest, ChecksTheWholeReusedBasis) {
    const auto selector = binary::setup(NID_X9_62_prime256v1, 4);
    const auto other = binary::setup(NID_X9_62_prime256v1, 4);
    auto mixed = selector;
    mixed.vector_h[2] = other.vector_h[2];
    EXPECT_THROW(protocol::setup(mixed, 8), std::invalid_argument);
    // The coefficient of H[2] is zero at index 2.
    // The generator must still be valid.
    EXPECT_THROW(binary::commit_selector(mixed, 2), std::invalid_argument);

    auto missing = selector;
    missing.vector_g[1] = selector.group_ctx->get_infinity();
    EXPECT_THROW(protocol::setup(missing, 8), std::invalid_argument);
}

TEST(Heterogeneous1oonRangeProofStandaloneTest, ReusesTwoPositionSelector) {
    const auto selector = binary::setup(NID_X9_62_prime256v1, 2);
    const auto pp = protocol::setup(selector, 8, 1);
    const auto [s, opening] = binary::commit_selector(selector, 1);
    const auto zero = selector.group_ctx->get_infinity();
    protocol::Statement statement;
    statement.selector = s;
    for (std::size_t j = 0; j < 2; ++j) {
        statement.bases.push_back({selector.g, zero, zero, selector.h});
        statement.outputs.push_back({selector.g, selector.h});
    }
    const auto one = selector.ring_ctx->get_one();
    const auto proof = protocol::prove(pp, statement, {opening, {one, one}});
    auto decoded = protocol::initialize_proof(pp);
    std::stringstream stream;
    ASSERT_TRUE((stream << proof) && (stream >> decoded));
    EXPECT_TRUE(protocol::verify(pp, statement, decoded));
}

class Heterogeneous1oonRangeProofTest : public ::testing::Test {
protected:
    Heterogeneous1oonRangeProofTest()
        : pp(protocol::setup(NID_X9_62_prime256v1, 4, 8, 1)), witness{} {
        const auto& sp = pp.selector;
        const auto pair = binary::commit_selector(sp, 3);
        statement.selector = pair.first;
        witness.opening = pair.second;

        // Only the image at the selected position will be replaced by F_j(a, b).
        // The remaining images require no openings.
        for (std::size_t j = 0; j < sp.vector_length; ++j) {
            statement.bases.push_back({sp.vector_g[j], sp.vector_h[j], sp.g, sp.h});
            statement.outputs.push_back({sp.h, sp.g});
        }
        set_preimage(256, 17);
    }

    // Recompute both outputs when changing a coordinate.
    // This keeps the map equations valid in tests of the interval alone.
    void set_preimage(std::uint64_t a, std::uint64_t b) {
        const auto& ring = pp.selector.ring_ctx;
        witness.preimage = {ZnElement(ring, BigInt(a)), ZnElement(ring, BigInt(b))};
        const auto i = witness.opening.index;
        const auto& bases = statement.bases[i];
        for (std::size_t q = 0; q < 2; ++q) {
            statement.outputs[i][q] = ec_point_msm(
                bases[2 * q], witness.preimage[0], bases[2 * q + 1], witness.preimage[1]);
        }
    }

    protocol::PublicParameters pp;
    protocol::Statement statement;
    protocol::Witness witness;
};

TEST_F(Heterogeneous1oonRangeProofTest, ChecksOnlyTheSpecifiedCoordinate) {
    // Only the unbounded coordinate can equal 256 in an eight-bit range proof.
    for (const std::uint64_t amount : {0U, 255U, 256U}) {
        set_preimage(256, amount);
        EXPECT_EQ(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)),
                  amount < 256);
    }
    pp.range_coordinate = 0;
    set_preimage(255, 256);
    EXPECT_TRUE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
}

TEST_F(Heterogeneous1oonRangeProofTest, BindsBothOutputsSelectorAndContext) {
    const auto proof = protocol::prove(pp, statement, witness, "map");
    ASSERT_TRUE(protocol::verify(pp, statement, proof, "map"));
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "other"));
    for (std::size_t q = 0; q < 2; ++q) {
        auto other = statement;
        other.outputs[3][q] = other.outputs[3][q] + pp.selector.u;
        EXPECT_FALSE(protocol::verify(pp, other, proof, "map"));
    }
    statement.selector = binary::commit_selector(pp.selector, 0).first;
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "map"));
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
}

TEST_F(Heterogeneous1oonRangeProofTest, RejectsSubproofSplicingAndBadOpenings) {
    const auto first = protocol::prove(pp, statement, witness);
    const auto other = protocol::prove(pp, statement, witness);
    auto mixed = first;
    mixed.range = other.range;
    EXPECT_FALSE(protocol::verify(pp, statement, mixed));
    mixed = first;
    mixed.homomorphism = other.homomorphism;
    EXPECT_FALSE(protocol::verify(pp, statement, mixed));
    mixed = first;
    mixed.binary = other.binary;
    EXPECT_FALSE(protocol::verify(pp, statement, mixed));
    mixed = first;
    mixed.representation = other.representation;
    EXPECT_FALSE(protocol::verify(pp, statement, mixed));
    witness.preimage[0] += pp.selector.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
}

TEST_F(Heterogeneous1oonRangeProofTest, RoundTripTruncationAndDimensions) {
    const auto valid = protocol::prove(pp, statement, witness);
    auto decoded = protocol::initialize_proof(pp);
    std::stringstream stream;
    stream << valid;
    ASSERT_TRUE(stream >> decoded);
    EXPECT_EQ(decoded, valid);
    EXPECT_TRUE(protocol::verify(pp, statement, decoded));
    std::istringstream truncated(stream.str().substr(0, stream.str().size() - 1));
    EXPECT_FALSE(truncated >> decoded);
    statement.bases.pop_back();
    EXPECT_FALSE(protocol::verify(pp, statement, valid));
}

TEST_F(Heterogeneous1oonRangeProofTest, BPPlusPlusUsesTheSharedSelectorAndOnlyOneCoordinate) {
    const auto params = protocol::setup_bp_plus_plus(pp.selector, 8, 1);
    EXPECT_EQ(params.range.g, pp.selector.g);
    EXPECT_EQ(params.range.h, pp.selector.h);

    // Keep 256 in the first coordinate throughout.
    // Both endpoints of the eight-bit interval are allowed in the second coordinate.
    for (std::uint64_t amount : {0u, 1u, 255u}) {
        set_preimage(256, amount);
        const auto proof = protocol::prove(params, statement, witness, "balance");
        ASSERT_TRUE(protocol::verify(params, statement, proof, "balance"));
        auto decoded = protocol::initialize_proof(params);
        std::stringstream wire;
        ASSERT_TRUE((wire << proof) && (wire >> decoded));
        ASSERT_EQ(decoded, proof);
        EXPECT_TRUE(protocol::verify(params, statement, decoded, "balance"));
        EXPECT_FALSE(protocol::verify(params, statement, decoded, "payment"));
        auto changed = params;
        changed.range_coordinate = 0;
        EXPECT_FALSE(protocol::verify(changed, statement, proof, "balance"));
    }
    set_preimage(255, 256);
    EXPECT_THROW(protocol::prove(params, statement, witness), std::invalid_argument);
    const auto first = protocol::setup_bp_plus_plus(pp.selector, 8, 0);
    EXPECT_TRUE(protocol::verify(first, statement, protocol::prove(first, statement, witness)));
    EXPECT_THROW(protocol::setup_bp_plus_plus(pp.selector, 8, 2), std::invalid_argument);
}

TEST_F(Heterogeneous1oonRangeProofTest, BPPlusPlusBindsVToThePreimageAndTheSelector) {
    const auto params = protocol::setup_bp_plus_plus(pp.selector, 8, 1);
    const auto proof = protocol::prove(params, statement, witness);
    const auto other = protocol::prove(params, statement, witness);
    ASSERT_TRUE(protocol::verify(params, statement, proof));

    // The two executions open the same value under different randomness.
    // The range proof must refer to the V used in the evaluation proof.
    auto changed = proof;
    changed.range = other.range;
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    changed = proof;
    changed.v.add_inplace(pp.selector.h);
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    changed = proof;
    changed.homomorphism = other.homomorphism;
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    changed = proof;
    changed.range.norm.x.pop_back();
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    statement.selector = binary::commit_selector(pp.selector, 2).first;
    EXPECT_FALSE(protocol::verify(params, statement, proof));
    EXPECT_FALSE(protocol::verify(params, statement, protocol::prove(params, statement, witness)));
}

TEST_F(Heterogeneous1oonRangeProofTest, BPPlusPlusChecksArithmeticContexts) {
    const auto bpp = protocol::setup_bp_plus_plus(pp.selector, 8, 1);
    const auto proof = protocol::prove(bpp, statement, witness);
    const auto other = protocol::setup_bp_plus_plus(NID_X9_62_prime256v1, 8, 8, 1);
    auto mixed = proof;
    mixed.p = other.selector.g;
    EXPECT_FALSE(protocol::verify(bpp, statement, mixed));
    auto opening = witness;
    opening.preimage[0] = ZnElement(other.selector.ring_ctx, witness.preimage[0].value);
    EXPECT_THROW(protocol::prove(bpp, statement, opening), std::invalid_argument);
    statement.bases[0][0] = other.selector.g;
    EXPECT_FALSE(protocol::verify(bpp, statement, proof));
    EXPECT_THROW(protocol::prove(bpp, statement, witness), std::invalid_argument);
}

TEST_F(Heterogeneous1oonRangeProofTest, ChecksTheRepresentationAndEvaluationContexts) {
    const auto params = protocol::setup_bp_plus_plus(pp.selector, 8, 1);
    const auto other = protocol::setup_bp_plus_plus(NID_X9_62_prime256v1, 8, 8, 1);
    const auto proof = protocol::prove(params, statement, witness);
    auto invalid = params;
    invalid.consistency = other.consistency;
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    EXPECT_THROW(protocol::prove(invalid, statement, witness), std::invalid_argument);
    invalid = params;
    ++invalid.commitment.rounds;
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    EXPECT_THROW(protocol::initialize_proof(invalid), std::invalid_argument);

    // P and S share G. The first n coordinates of P - S use H instead.
    invalid = params;
    std::swap(invalid.commitment.vector_g[0], invalid.commitment.vector_g[1]);
    EXPECT_THROW(protocol::initialize_proof(invalid), std::invalid_argument);
    EXPECT_THROW(protocol::prove(invalid, statement, witness), std::invalid_argument);
    invalid = params;
    std::swap(invalid.consistency.g[0], invalid.consistency.g[1]);
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    invalid = params;
    std::swap(invalid.consistency.g.back(), invalid.consistency.g[params.selector.vector_length]);
    EXPECT_THROW(protocol::initialize_proof(invalid), std::invalid_argument);

    auto changed = proof;
    changed.binary.tau = ZnElement();
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    changed = proof;
    changed.representation.a = ZnElement(other.selector.ring_ctx, proof.representation.a.value);
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    changed = proof;
    changed.homomorphism.equality_proof.a = ZnElement();
    EXPECT_FALSE(protocol::verify(params, statement, changed));
}

} // namespace
