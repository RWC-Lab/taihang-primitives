#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <cstdint>
#include <sstream>
#include <stdexcept>
#include <utility>

#include <taihang/zkp/k_out_of_n_protocols/homogeneous_koon_range_proof.hpp>

namespace {

using namespace taihang;
namespace protocol = taihang::zkp::koon::homogeneous_range;
namespace range = taihang::zkp::range_proofs::aggregate_range;

class HomogeneousKoonRangeProofTest : public ::testing::Test {
protected:
    // Use both endpoints of the eight-bit interval at nonconsecutive positions.
    // Three selected values require padding in the ordinary Bulletproof.
    HomogeneousKoonRangeProofTest()
        : pp(protocol::setup(NID_X9_62_prime256v1, 8, 3, 8)),
          witness{{7, 0, 3}, {ZnElement(pp.subset.ring_ctx, BigInt(uint64_t{0})),
                    ZnElement(pp.subset.ring_ctx, BigInt(uint64_t{17})),
                    ZnElement(pp.subset.ring_ctx, BigInt(uint64_t{255}))},
                    gen_random_znelement_vector(pp.subset.ring_ctx, 3)},
          statement{pp.subset.vector_g} {
        update_statement();
    }

    void update_statement() {
        for (std::size_t i = 0; i < pp.subset.threshold; ++i) {
            statement.commitments[witness.indices[i]] =
                pp.subset.g * witness.randomness[i] + pp.subset.h * witness.values[i];
        }
    }

    protocol::Proof empty() const {
        return protocol::initialize_proof(pp);
    }

    protocol::PublicParameters pp;
    protocol::Witness witness;
    protocol::Statement statement;
};

TEST_F(HomogeneousKoonRangeProofTest, AcceptsArbitraryThresholdAndBoundaryValues) {
    EXPECT_TRUE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsOutOfRangeSelectedValue) {
    witness.values[0] = ZnElement(pp.subset.ring_ctx, BigInt(uint64_t{256}));
    update_statement();
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
    witness.values[0] = ZnElement(pp.subset.ring_ctx, pp.subset.ring_ctx->modulus - kBigIntOne);
    update_statement();
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsWrongOpeningAndSelectedIndex) {
    protocol::Witness wrong = witness;
    wrong.randomness[0] += pp.subset.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, wrong)));
    wrong = witness;
    wrong.values[1] += pp.subset.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, wrong)));
    wrong = witness;
    wrong.indices[0] = 1;
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, wrong)));
}

TEST_F(HomogeneousKoonRangeProofTest, BindsContextAndPublicStatement) {
    const protocol::Proof proof = protocol::prove(pp, statement, witness, "a");
    EXPECT_TRUE(protocol::verify(pp, statement, proof, "a"));
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "b"));
    for (std::size_t j = 0; j < pp.subset.statement_count; ++j) {
        protocol::Statement changed = statement;
        changed.commitments[j] = changed.commitments[j] + pp.subset.h;
        EXPECT_FALSE(protocol::verify(pp, changed, proof, "a"));
    }
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsSplicingAndBridgeTampering) {
    const protocol::Proof first = protocol::prove(pp, statement, witness);
    const protocol::Proof second = protocol::prove(pp, statement, witness);
    // The two range proofs bound the same values
    // but use different selection commitments in their transcripts.
    protocol::Proof proof = first;
    proof.range = second.range;
    EXPECT_FALSE(protocol::verify(pp, statement, proof));
    proof = first;
    proof.range.t1 = proof.range.t1 + pp.subset.g;
    EXPECT_FALSE(protocol::verify(pp, statement, proof));
    proof = first;
    proof.subset.c_c[0] = proof.subset.c_c[0] + pp.subset.g;
    EXPECT_FALSE(protocol::verify(pp, statement, proof));
}

TEST_F(HomogeneousKoonRangeProofTest, PositiveRangeBindsBothIntervalsToOneSubset) {
    pp.interval = protocol::Interval::Positive;
    EXPECT_FALSE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));

    // At v = 1 the shifted value is zero.
    // Both range proofs refer to the same commitments with the same weights.
    witness.values.front() = pp.subset.ring_ctx->get_one();
    update_statement();
    const auto valid = protocol::prove(pp, statement, witness, "positive");
    ASSERT_TRUE(valid.shifted);
    EXPECT_TRUE(protocol::verify(pp, statement, valid, "positive"));
    std::stringstream stream;
    stream << valid;
    auto decoded = empty();
    ASSERT_TRUE(stream >> decoded);
    EXPECT_EQ(valid, decoded);
    decoded.shifted.reset();
    EXPECT_FALSE(protocol::verify(pp, statement, decoded, "positive"));
    const auto other = protocol::prove(pp, statement, witness, "positive");
    decoded.shifted = other.shifted;
    EXPECT_FALSE(protocol::verify(pp, statement, decoded, "positive"));
    pp.interval = protocol::Interval::Nonnegative;
    EXPECT_FALSE(protocol::verify(pp, statement, valid, "positive"));
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsReblindedSelectorAfterRangeCommitments) {
    // Changing a correction term also changes x_1 and x_2 in Figure 5.
    auto proof = protocol::prove(pp, statement, witness);
    proof.subset.c_p[0] = proof.subset.c_p[0] + pp.subset.u;
    proof.subset.z_p += pp.subset.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(pp, statement, proof));
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsDimensionAndNestedProofTampering) {
    const protocol::Proof valid = protocol::prove(pp, statement, witness);
    protocol::Proof proof = valid;
    proof.range.inner_product.left.pop_back();
    EXPECT_FALSE(protocol::verify(pp, statement, proof));
    proof = valid;
    proof.subset.linear_binary.f.pop_back();
    EXPECT_FALSE(protocol::verify(pp, statement, proof));
    protocol::Statement changed = statement;
    changed.commitments.pop_back();
    EXPECT_FALSE(protocol::verify(pp, changed, valid));
}

TEST_F(HomogeneousKoonRangeProofTest, SerializationAndTruncation) {
    const protocol::Proof proof = protocol::prove(pp, statement, witness);
    std::stringstream stream;
    stream << proof;
    protocol::Proof decoded = empty();
    stream >> decoded;
    ASSERT_TRUE(stream);
    EXPECT_EQ(decoded, proof);
    EXPECT_TRUE(protocol::verify(pp, statement, decoded));
    const std::string bytes = stream.str();
    for (std::size_t n = 0; n < bytes.size(); n += 7) {
        std::istringstream input(bytes.substr(0, n));
        decoded = empty();
        input >> decoded;
        ASSERT_TRUE(input.fail());
    }
}

TEST(HomogeneousKoonRangeProofStandaloneTest, HandlesThresholdExtremes) {
    for (const auto& [n, k] : {std::pair{2U, 1U}, {2U, 2U}, {4U, 4U}}) {
        const auto pp = protocol::setup(NID_X9_62_prime256v1, n, k, 4);
        protocol::Witness witness;
        protocol::Statement statement{pp.subset.vector_g};
        for (std::size_t j = 0; j < k; ++j) {
            witness.indices.push_back(j);
            witness.values.emplace_back(pp.subset.ring_ctx, BigInt(uint64_t{j}));
            witness.randomness.push_back(pp.subset.ring_ctx->get_zero());
            statement.commitments[j] = pp.subset.h * witness.values.back();
        }
        EXPECT_TRUE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
    }
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsEveryEmbeddedRangeResponseTampering) {
    const protocol::Proof valid = protocol::prove(pp, statement, witness, "embedded-range");
    ASSERT_TRUE(protocol::verify(pp, statement, valid, "embedded-range"));
    const ZnElement one = pp.subset.ring_ctx->get_one();

    // The embedded argument has three scalar responses from the range polynomial
    // and two from the final inner-product opening.
    for (std::size_t field = 0; field < 5; ++field) {
        protocol::Proof proof = valid;
        ZnElement* responses[] = {&proof.range.taux, &proof.range.mu, &proof.range.t,
            &proof.range.inner_product.a, &proof.range.inner_product.b};
        *responses[field] += one;
        EXPECT_FALSE(protocol::verify(pp, statement, proof, "embedded-range"));
    }
    for (std::size_t round = 0; round < pp.range.rounds; ++round) {
        protocol::Proof proof = valid;
        proof.range.inner_product.left[round] =
            proof.range.inner_product.left[round] + pp.subset.g;
        EXPECT_FALSE(protocol::verify(pp, statement, proof, "embedded-range"));
        proof = valid;
        proof.range.inner_product.right[round] =
            proof.range.inner_product.right[round] + pp.subset.h;
        EXPECT_FALSE(protocol::verify(pp, statement, proof, "embedded-range"));
    }
}

TEST_F(HomogeneousKoonRangeProofTest, RejectsSelectorSplicingWithEmbeddedRange) {
    const protocol::Proof first = protocol::prove(pp, statement, witness, "parent-binding");
    const protocol::Proof second = protocol::prove(pp, statement, witness, "parent-binding");
    protocol::Proof proof = first;
    proof.subset = second.subset;
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "parent-binding"));
    proof = first;
    proof.range.a = proof.range.a + pp.subset.g;
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "parent-binding"));
    proof = first;
    proof.range.s = proof.range.s + pp.subset.h;
    EXPECT_FALSE(protocol::verify(pp, statement, proof, "parent-binding"));
}

TEST_F(HomogeneousKoonRangeProofTest, BulletproofsPlusPlusSelectsUnorderedValues) {
    // The witness lists positions 7, 0, 3. Their weights are 1, z, z^2 in this order,
    // independently of the public indices.
    const auto& sp = pp.subset;
    const auto params = protocol::setup_bp_plus_plus(
        sp.group_ctx, sp.ring_ctx, sp.g, sp.h, 8, 3, 8);
    const auto proof = protocol::prove(params, statement, witness, "subset");
    EXPECT_TRUE(protocol::verify(params, statement, proof, "subset"));
    EXPECT_FALSE(protocol::verify(params, statement, proof, "other"));
    auto decoded = protocol::initialize_proof(params);
    std::stringstream wire;
    ASSERT_TRUE((wire << proof) && (wire >> decoded));
    EXPECT_EQ(decoded, proof);
    EXPECT_TRUE(protocol::verify(params, statement, decoded, "subset"));
    EXPECT_EQ(wire.peek(), std::char_traits<char>::eof());
    std::istringstream truncated(wire.str().substr(0, wire.view().size() - 1));
    EXPECT_FALSE(truncated >> decoded);

    auto changed = protocol::prove(params, statement, witness, "subset");
    changed.range = proof.range;
    EXPECT_FALSE(protocol::verify(params, statement, changed, "subset"));
    changed = proof;
    changed.range.c_l = changed.range.c_l + sp.h;
    EXPECT_FALSE(protocol::verify(params, statement, changed, "subset"));
    changed = proof;
    changed.subset.z_p += sp.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(params, statement, changed, "subset"));
    changed = proof;
    changed.subset.c_c.front().add_inplace(sp.g);
    EXPECT_FALSE(protocol::verify(params, statement, changed, "subset"));
    changed = proof;
    changed.subset.linear_binary.f.front() += sp.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(params, statement, changed, "subset"));
    auto other = statement;
    other.commitments[1].add_inplace(sp.h);
    EXPECT_FALSE(protocol::verify(params, other, proof, "subset"));
    std::swap(statement.commitments[0], statement.commitments[7]);
    EXPECT_FALSE(protocol::verify(params, statement, proof, "subset"));
}

TEST_F(HomogeneousKoonRangeProofTest, BulletproofsPlusPlusProvesBothBoundsTogether) {
    const auto& sp = pp.subset;
    const auto positive = protocol::setup_bp_plus_plus(
        sp.group_ctx, sp.ring_ctx, sp.g, sp.h, 8, 3, 8, protocol::Interval::Positive);
    EXPECT_THROW(protocol::prove(positive, statement, witness), std::invalid_argument);

    // Replacing the first value by one gives a valid zero in the shifted row.
    witness.values[0] = sp.ring_ctx->get_one();
    update_statement();
    const auto proof = protocol::prove(positive, statement, witness);
    EXPECT_TRUE(protocol::verify(positive, statement, proof));
    const auto nonnegative = protocol::setup_bp_plus_plus(
        sp.group_ctx, sp.ring_ctx, sp.g, sp.h, 8, 3, 8);
    EXPECT_FALSE(protocol::verify(nonnegative, statement, proof));

    // Change only the opening first.
    // Then recompute the public commitment for 256
    // so that the last check concerns the upper bound alone.
    witness.randomness[2] += sp.ring_ctx->get_one();
    EXPECT_FALSE(protocol::verify(
        positive, statement, protocol::prove(positive, statement, witness)));
    witness.values[2] += sp.ring_ctx->get_one();
    update_statement();
    EXPECT_THROW(protocol::prove(positive, statement, witness), std::invalid_argument);
}

TEST(HomogeneousKoonRangeProofStandaloneTest, BulletproofsPlusPlusThresholdExtremes) {
    for (const auto k : {1U, 2U}) {
        const auto pp = protocol::setup_bp_plus_plus(NID_X9_62_prime256v1, 2, k, 4);
        protocol::Witness witness;
        protocol::Statement statement{pp.subset.vector_g};
        for (std::size_t j = 0; j < k; ++j) {
            witness.indices.push_back(j);
            witness.values.push_back(pp.subset.ring_ctx->get_zero());
            witness.randomness.push_back(pp.subset.ring_ctx->get_zero());
            statement.commitments[j] = pp.subset.group_ctx->get_infinity();
        }
        EXPECT_TRUE(protocol::verify(pp, statement, protocol::prove(pp, statement, witness)));
    }
}

TEST_F(HomogeneousKoonRangeProofTest, ChecksBothRangeProofsAndAllAggregateBases) {
    const auto& sp = pp.subset;
    const auto positive = protocol::setup(sp.group_ctx, sp.ring_ctx, sp.g, sp.h, 8, 3, 8,
                                           protocol::Interval::Positive);
    witness.values.front() = sp.ring_ctx->get_one();
    update_statement();
    const auto proof = protocol::prove(positive, statement, witness);
    ASSERT_TRUE(protocol::verify(positive, statement, proof));
    const auto other = protocol::setup(sp.curve_id, 8, 3, 8);
    auto invalid = statement;
    invalid.commitments.front() = other.subset.g;
    EXPECT_FALSE(protocol::verify(positive, invalid, proof));

    auto changed = proof;
    changed.subset.c_c.back() = other.subset.h;
    EXPECT_FALSE(protocol::verify(positive, statement, changed));
    changed = proof;
    changed.range.inner_product.left.back() = other.subset.g;
    EXPECT_FALSE(protocol::verify(positive, statement, changed));
    changed = proof;
    changed.shifted->inner_product.right.back() = other.subset.g;
    EXPECT_FALSE(protocol::verify(positive, statement, changed));
}

TEST_F(HomogeneousKoonRangeProofTest, BulletproofsPlusPlusChecksArithmeticContexts) {
    const auto& sp = pp.subset;
    const auto bpp = protocol::setup_bp_plus_plus(sp.group_ctx, sp.ring_ctx, sp.g, sp.h, 8, 3, 8);
    const auto proof = protocol::prove(bpp, statement, witness);
    const auto other = protocol::setup_bp_plus_plus(NID_X9_62_prime256v1, 8, 3, 8);
    auto mixed = proof;
    mixed.subset.c_p.back() = other.subset.g;
    EXPECT_FALSE(protocol::verify(bpp, statement, mixed));
    mixed = proof;
    mixed.subset.z_p = ZnElement(other.subset.ring_ctx, proof.subset.z_p.value);
    EXPECT_FALSE(protocol::verify(bpp, statement, mixed));
    witness.randomness[0] = ZnElement(other.subset.ring_ctx, witness.randomness[0].value);
    EXPECT_THROW(protocol::prove(bpp, statement, witness), std::invalid_argument);
    statement.commitments[0] = other.subset.h;
    EXPECT_FALSE(protocol::verify(bpp, statement, proof));
}

TEST_F(HomogeneousKoonRangeProofTest, ChecksTheSelectionBasisAndEmbeddedProofs) {
    const auto& sp = pp.subset;
    const auto params = protocol::setup_bp_plus_plus(
        sp.group_ctx, sp.ring_ctx, sp.g, sp.h, sp.statement_count, sp.threshold, 8);
    const auto proof = protocol::prove(params, statement, witness);

    auto invalid = params;
    invalid.subset.index_g[0] = pp.subset.group_ctx->get_infinity();
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    EXPECT_THROW(protocol::prove(invalid, statement, witness), std::invalid_argument);
    invalid = params;
    invalid.range.circuit.max_aggregation *= 2;
    EXPECT_FALSE(protocol::verify(invalid, statement, proof));
    EXPECT_THROW(protocol::initialize_proof(invalid), std::invalid_argument);

    auto changed = proof;
    changed.subset.logarithmic_binary.inner_product.b = ZnElement();
    EXPECT_FALSE(protocol::verify(params, statement, changed));
    auto original = protocol::prove(pp, statement, witness);
    original.range.inner_product.a = ZnElement();
    EXPECT_FALSE(protocol::verify(pp, statement, original));
}

} // namespace
