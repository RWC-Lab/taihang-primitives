#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <limits>
#include <sstream>
#include <stdexcept>
#include <utility>

#include <taihang/zkp/k_out_of_n_protocols/heterogeneous_koon_range_proof.hpp>

namespace {
using namespace taihang;
namespace knowledge = taihang::zkp::koon::heterogeneous_range;
namespace heterogeneous = taihang::zkp::koon::heterogeneous;
namespace evaluation = taihang::zkp::nizk::homomorphism_evaluation;

class HeterogeneousKoonRangeProofTest : public ::testing::Test {
protected:
    HeterogeneousKoonRangeProofTest() : pp(knowledge::setup(NID_X9_62_prime256v1, 4, 2, 2, 2, 8)) {
        const evaluation::PublicParameters& cp = pp.core.commitment;
        // The first witness entry belongs to public position 3.
        // Its bridge coefficient must therefore be z^5 even though it is supplied first.
        witness.indices = {3, 0};
        witness.randomness = gen_random_znelement_vector(cp.ring_ctx, 2);
        for (std::size_t i = 0; i < 2; ++i) {
            witness.openings.push_back({ZnElement(cp.ring_ctx, BigInt(uint64_t{i + 3})),
                                        ZnElement(cp.ring_ctx, BigInt(uint64_t{i + 17}))});
        }
        statement.bases.assign(4, std::vector<ECPoint>(4, ECPoint(cp.group_ctx)));
        statement.outputs.assign(4, std::vector<ECPoint>(2, ECPoint(cp.group_ctx)));
        for (std::size_t j = 0; j < 4; ++j) {
            for (ECPoint& base : statement.bases[j]) {
                base = cp.group_ctx->gen_random();
            }
            for (ECPoint& output : statement.outputs[j]) {
                output = cp.group_ctx->gen_random();
            }
        }
        update_outputs();
    }
    void update_outputs() {
        // Evaluate the two original rows on the preimage alone.
        // The extra blinding coordinate contributes only to the aggregate commitment.
        for (std::size_t i = 0; i < 2; ++i) {
            const std::size_t j = witness.indices[i];
            for (std::size_t q = 0; q < 2; ++q) {
                statement.outputs[j][q] = ec_point_msm(statement.bases[j][q * 2],
                    witness.openings[i][0],
                    statement.bases[j][q * 2 + 1], witness.openings[i][1]);
            }
        }
    }
    knowledge::PublicParameters pp;
    knowledge::Witness witness;
    knowledge::Statement statement;
};

TEST_F(HeterogeneousKoonRangeProofTest, AcceptsDistinctMultiInputMultiOutputMaps) {
    const knowledge::Proof proof = knowledge::prove(pp, statement, witness);
    EXPECT_TRUE(knowledge::verify(pp, statement, proof));
}

TEST_F(HeterogeneousKoonRangeProofTest, FreshMasksProduceDifferentProofs) {
    const knowledge::Proof first = knowledge::prove(pp, statement, witness);
    const knowledge::Proof second = knowledge::prove(pp, statement, witness);
    EXPECT_NE(first, second);
    EXPECT_TRUE(knowledge::verify(pp, statement, second));
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsWrongOpeningInEveryCoordinate) {
    const std::shared_ptr<Zn> ring = pp.core.commitment.ring_ctx;
    for (std::size_t i = 0; i < 2; ++i) {
        for (std::size_t a = 0; a < 2; ++a) {
            knowledge::Witness wrong = witness;
            wrong.openings[i][a] += ring->get_one();
            EXPECT_FALSE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, wrong)));
        }
    }
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsWrongSelectedIndexAndChangedSelectedOutput) {
    knowledge::Witness wrong = witness;
    wrong.indices[0] = 1;
    EXPECT_FALSE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, wrong)));
    knowledge::Statement changed = statement;
    changed.outputs[3][1] = changed.outputs[3][1] + pp.core.selection.u;
    EXPECT_FALSE(knowledge::verify(pp, changed, knowledge::prove(pp, changed, witness)));
}

TEST_F(HeterogeneousKoonRangeProofTest, BindsContextEveryMapAndEveryPublicOutput) {
    const knowledge::Proof proof = knowledge::prove(pp, statement, witness, "a");
    EXPECT_TRUE(knowledge::verify(pp, statement, proof, "a"));
    EXPECT_FALSE(knowledge::verify(pp, statement, proof, "b"));
    for (std::size_t j = 0; j < 4; ++j) {
        knowledge::Statement changed = statement;
        changed.bases[j][0] = changed.bases[j][0] + pp.core.selection.u;
        EXPECT_FALSE(knowledge::verify(pp, changed, proof, "a"));
        changed = statement;
        changed.outputs[j][0] = changed.outputs[j][0] + pp.core.selection.u;
        EXPECT_FALSE(knowledge::verify(pp, changed, proof, "a"));
    }
}

TEST_F(HeterogeneousKoonRangeProofTest, AcceptsArbitraryUnselectedOutputsAndMaps) {
    statement.outputs[1][0] = pp.core.commitment.group_ctx->get_infinity();
    statement.bases[2][0] = pp.core.selection.u;
    EXPECT_TRUE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsSplicedConsistencySelectionOrEvaluation) {
    const knowledge::Proof first = knowledge::prove(pp, statement, witness);
    const knowledge::Proof second = knowledge::prove(pp, statement, witness);
    // Both proofs are valid for the same public maps.
    // Each evaluation still refers to the particular P fixed in its own execution.
    knowledge::Proof proof = first;
    heterogeneous::Proof& core = proof.core;
    const heterogeneous::Proof& other = second.core;
    core.consistency = other.consistency;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = first;
    core.selection = other.selection;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = first;
    core.evaluations[0] = other.evaluations[0];
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsCommitmentAndNestedResponseTampering) {
    const knowledge::Proof valid = knowledge::prove(pp, statement, witness);
    knowledge::Proof proof = valid;
    heterogeneous::Proof& core = proof.core;
    core.p = core.p + pp.core.selection.u;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = valid;
    core.s = core.s + pp.core.selection.u;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = valid;
    core.evaluations[0].f += pp.core.commitment.ring_ctx->get_one();
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = valid;
    core.consistency.a += pp.core.commitment.ring_ctx->get_one();
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsMalformedStatementAndProofDimensions) {
    const knowledge::Proof valid = knowledge::prove(pp, statement, witness);
    knowledge::Statement changed = statement;
    changed.bases[0].pop_back();
    EXPECT_FALSE(knowledge::verify(pp, changed, valid));
    changed = statement;
    changed.outputs[0].pop_back();
    EXPECT_FALSE(knowledge::verify(pp, changed, valid));
    knowledge::Proof proof = valid;
    heterogeneous::Proof& core = proof.core;
    core.evaluations.pop_back();
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = valid;
    core.selection.inner_product.left.pop_back();
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = valid;
    core.consistency.right.pop_back();
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
}

TEST_F(HeterogeneousKoonRangeProofTest, SerializationAndTruncation) {
    const knowledge::Proof proof = knowledge::prove(pp, statement, witness);
    std::stringstream stream;
    stream << proof;
    knowledge::Proof decoded = knowledge::initialize_proof(pp);
    stream >> decoded;
    ASSERT_TRUE(stream);
    EXPECT_EQ(proof, decoded);
    EXPECT_TRUE(knowledge::verify(pp, statement, decoded));
    const std::string bytes = stream.str();
    for (std::size_t n = 0; n < bytes.size(); n += 11) {
        std::istringstream input(bytes.substr(0, n));
        decoded = knowledge::initialize_proof(pp);
        input >> decoded;
        ASSERT_TRUE(input.fail());
    }
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsDuplicateOutOfRangeAndWrongDimensionWitnesses) {
    knowledge::Witness wrong = witness;
    wrong.indices[0] = wrong.indices[1];
    EXPECT_THROW(knowledge::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.indices[0] = 4;
    EXPECT_THROW(knowledge::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.openings[0].pop_back();
    EXPECT_THROW(knowledge::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.randomness.pop_back();
    EXPECT_THROW(knowledge::prove(pp, statement, wrong), std::invalid_argument);
}

TEST_F(HeterogeneousKoonRangeProofTest, UsesCallerSuppliedBridgeRandomness) {
    const knowledge::Proof proof = knowledge::prove(pp, statement, witness);

    // The range proof has n weights.
    // For an unsorted subset, opening i has weight w[indices[i]] in the aggregate commitment.
    const std::vector<ZnElement> weights = knowledge::aggregate_weights(pp, statement, proof);
    ECPoint aggregate = pp.range.group_ctx->get_infinity();
    for (std::size_t i = 0; i < witness.indices.size(); ++i) {
        aggregate = aggregate
                  + (pp.range.g * witness.randomness[i]
                     + pp.range.h * witness.openings[i][0]) * weights[witness.indices[i]];
    }
    EXPECT_EQ(proof.range.aggregate, aggregate);
}

TEST_F(HeterogeneousKoonRangeProofTest, SupportsAnotherCoordinateAndBindsTheChoice) {
    pp.range_coordinate = 1;
    witness.openings[0][0] = ZnElement(pp.range.ring_ctx, BigInt(uint64_t{256}));
    update_outputs();
    const auto proof = knowledge::prove(pp, statement, witness);
    ASSERT_TRUE(knowledge::verify(pp, statement, proof));
    pp.range_coordinate = 0;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    pp.range_coordinate = 1;
    witness.openings[1][1] = ZnElement(pp.range.ring_ctx, BigInt(uint64_t{256}));
    update_outputs();
    EXPECT_FALSE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
    EXPECT_THROW(knowledge::setup(NID_X9_62_prime256v1, 4, 2, 2, 2, 8, 2),
                 std::invalid_argument);
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsOutOfRangeAndNegativeSelectedValue) {
    witness.openings[0][0] = ZnElement(pp.range.ring_ctx, BigInt(uint64_t{256}));
    update_outputs();
    EXPECT_FALSE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
    witness.openings[0][0] = ZnElement(pp.range.ring_ctx, pp.range.ring_ctx->modulus - kBigIntOne);
    update_outputs();
    EXPECT_FALSE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
}

TEST_F(HeterogeneousKoonRangeProofTest, RangeAppliesOnlyToCoordinateZeroAndAcceptsUpperBoundary) {
    witness.openings[0][0] = ZnElement(pp.range.ring_ctx, BigInt(uint64_t{255}));
    witness.openings[0][1] = ZnElement(pp.range.ring_ctx, pp.range.ring_ctx->modulus - kBigIntOne);
    update_outputs();
    EXPECT_TRUE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsAggregateTamperingAndAnotherExecutionRangeProof) {
    const knowledge::Proof first = knowledge::prove(pp, statement, witness);
    const knowledge::Proof second = knowledge::prove(pp, statement, witness);
    knowledge::Proof proof = first;
    proof.range = second.range;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = first;
    proof.range.aggregate = proof.range.aggregate + pp.range.g;
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
    proof = first;
    proof.core.evaluations.back().equality_proof.a += pp.range.ring_ctx->get_one();
    EXPECT_FALSE(knowledge::verify(pp, statement, proof));
}

TEST_F(HeterogeneousKoonRangeProofTest, RejectsChangedThresholdAndParameterDimensions) {
    const knowledge::Proof proof = knowledge::prove(pp, statement, witness);
    knowledge::PublicParameters changed = pp;
    changed.core.threshold = 1;
    EXPECT_FALSE(knowledge::verify(changed, statement, proof));
    changed = pp;
    changed.core.opening_length = 0;
    EXPECT_FALSE(knowledge::verify(changed, statement, proof));
    changed = pp;
    changed.core.commitment.vector_g.pop_back();
    EXPECT_FALSE(knowledge::verify(changed, statement, proof));
    changed = pp;
    changed.core.selection.vector_h.pop_back();
    EXPECT_FALSE(knowledge::verify(changed, statement, proof));
    changed = pp;
    changed.range.vector_h.pop_back();
    EXPECT_FALSE(knowledge::verify(changed, statement, proof));
}

TEST_F(HeterogeneousKoonRangeProofTest,
       RejectsUnexpectedEvaluationCountAndNonCanonicalFinalScalar) {
    const knowledge::Proof proof = knowledge::prove(pp, statement, witness);
    const heterogeneous::Proof& core = proof.core;

    // Locate the count after the two nested proofs.
    // It includes the extra evaluation for V in addition to the public output rows.
    std::ostringstream prefix;
    prefix << core.p << core.s << core.a_x << core.f << core.selection << core.consistency;
    std::ostringstream stream;
    stream << proof;
    std::string bytes = stream.str();
    const std::uint64_t count = std::numeric_limits<std::uint64_t>::max();
    bytes.replace(prefix.str().size(), sizeof(count), reinterpret_cast<const char*>(&count),
        sizeof(count));
    std::istringstream input(bytes);
    knowledge::Proof decoded = knowledge::initialize_proof(pp);
    input >> decoded;
    EXPECT_TRUE(input.fail());
    bytes = stream.str();

    // The modulus is the first integer outside the canonical scalar interval [0, q).
    const std::vector<uint8_t> modulus = pp.core.commitment.ring_ctx->modulus.to_bytes();
    bytes.replace(bytes.size() - modulus.size(), modulus.size(),
                  reinterpret_cast<const char*>(modulus.data()), modulus.size());
    std::istringstream invalid_scalar(bytes);
    decoded = knowledge::initialize_proof(pp);
    invalid_scalar >> decoded;
    EXPECT_TRUE(invalid_scalar.fail());
}

TEST(HeterogeneousKoonRangeProofStandaloneTest,
     HandlesSingleInstanceFullThresholdAndRectangularMaps) {
    const std::vector<std::vector<std::size_t>> test_dimensions = {
        {1, 1, 1, 1}, {2, 2, 1, 1}, {4, 4, 2, 1}, {8, 3, 3, 2}
    };
    for (const std::vector<std::size_t>& dimensions : test_dimensions) {
        const std::size_t n = dimensions[0];
        const std::size_t k = dimensions[1];
        const std::size_t d = dimensions[2];
        const std::size_t q = dimensions[3];
        const knowledge::PublicParameters pp = knowledge::setup(
            NID_X9_62_prime256v1, n, k, d, q, 8);
        const evaluation::PublicParameters& cp = pp.core.commitment;
        knowledge::Statement statement;
        knowledge::Witness witness;
        for (std::size_t j = 0; j < n; ++j) {
            statement.bases.push_back(cp.group_ctx->gen_random(d * q));
            statement.outputs.push_back(cp.group_ctx->gen_random(q));
        }
        for (std::size_t i = 0; i < k; ++i) {
            witness.indices.push_back(n - 1 - i);
            witness.randomness.push_back(cp.ring_ctx->gen_random());
            witness.openings.push_back(gen_random_znelement_vector(cp.ring_ctx, d));
            witness.openings.back()[0] = ZnElement(cp.ring_ctx, BigInt(uint64_t{i % 256}));
            const std::size_t j = witness.indices.back();
            for (std::size_t output = 0; output < q; ++output) {
                const auto* row = statement.bases[j].data() + output * d;
                const std::vector<ECPoint> bases(row, row + d);
                statement.outputs[j][output] = ec_point_msm(bases, witness.openings.back());
            }
        }
        EXPECT_TRUE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
        witness.openings[0][0] += cp.ring_ctx->get_one();
        EXPECT_FALSE(knowledge::verify(pp, statement, knowledge::prove(pp, statement, witness)));
    }
}

TEST(HeterogeneousKoonRangeProofStandaloneTest, BPPlusPlusUsesPublicPositionsForTheBridge) {
    for (const auto& [n, k] : {std::pair{1u, 1u}, {4u, 4u}, {8u, 3u}}) {
        const auto pp = knowledge::setup_bp_plus_plus(NID_X9_62_prime256v1, n, k, 2, 1, 12, 1);
        const auto& cp = pp.core.commitment;
        const auto& basis = pp.core.selection;
        const auto high = ZnElement(cp.ring_ctx, BigInt(4095));
        knowledge::Statement statement;
        knowledge::Witness witness;
        for (std::size_t j = 0; j < n; ++j) {
            statement.bases.push_back(cp.group_ctx->gen_random(2));
            statement.outputs.push_back(cp.group_ctx->gen_random(1));
        }

        // Start at the last public position and wrap around.
        // Only the second coordinate is bounded, so the first one may be -1.
        for (std::size_t i = 0; i < k; ++i) {
            const auto j = (n - 1 + i) % n;
            witness.indices.push_back(j);
            witness.openings.push_back(
                {-cp.ring_ctx->get_one(), i ? cp.ring_ctx->get_zero() : high});
            witness.randomness.push_back(cp.ring_ctx->gen_random());
            statement.outputs[j][0] = ec_point_msm(statement.bases[j], witness.openings.back());
        }
        const auto proof = knowledge::prove(pp, statement, witness, "map");
        ASSERT_TRUE(knowledge::verify(pp, statement, proof, "map"));
        EXPECT_FALSE(knowledge::verify(pp, statement, proof, "other"));
        const auto weights = knowledge::aggregate_weights(pp, statement, proof, "map");
        ASSERT_EQ(weights.size(), n);

        // Reconstruct V from the individual openings.
        // Unselected blocks in P are zero and contribute no point to this sum.
        auto sum = cp.group_ctx->get_infinity();
        for (std::size_t i = 0; i < k; ++i) {
            sum.add_inplace((basis.g * witness.randomness[i] + basis.h * witness.openings[i][1])
                            * weights[witness.indices[i]]);
        }
        EXPECT_EQ(sum, proof.range.aggregate);
        EXPECT_EQ(proof.core.evaluations.size(), 2u);
        auto decoded = knowledge::initialize_proof(pp);
        std::stringstream wire;
        ASSERT_TRUE((wire << proof) && (wire >> decoded));
        EXPECT_EQ(proof, decoded);
        EXPECT_TRUE(knowledge::verify(pp, statement, decoded, "map"));
        EXPECT_EQ(wire.peek(), std::char_traits<char>::eof());
        std::istringstream truncated(wire.str().substr(0, wire.str().size() - 1));
        EXPECT_FALSE(truncated >> decoded);
        witness.openings[0][1] += cp.ring_ctx->get_one();
        EXPECT_THROW(knowledge::prove(pp, statement, witness), std::invalid_argument);
    }
}

TEST(HeterogeneousKoonRangeProofStandaloneTest, BPPlusPlusChecksTheAdditionalEvaluation) {
    const auto pp = knowledge::setup_bp_plus_plus(NID_X9_62_prime256v1, 4, 2, 1, 1, 16);
    const auto& sp = pp.core.selection;
    const auto one = sp.ring_ctx->get_one();
    knowledge::Statement statement;
    for (const auto& g : sp.vector_g) {
        statement.bases.push_back({g});
        statement.outputs.push_back({g});
    }
    knowledge::Witness witness{{3, 0}, {{one}, {one}}, {one, one}};
    const auto valid = knowledge::prove(pp, statement, witness);
    ASSERT_TRUE(knowledge::verify(pp, statement, valid));
    auto changed = valid;
    changed.range = knowledge::prove(pp, statement, witness).range;
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));
    changed = valid;
    changed.range.aggregate.add_inplace(sp.g);
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));

    // A scalar output requires one evaluation for the map and a second for V.
    // Check the response and the presence of this last equation separately.
    changed = valid;
    changed.core.evaluations.back().f += one;
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));
    changed = valid;
    changed.core.evaluations.pop_back();
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));
    changed = valid;
    changed.range.argument.norm.l.clear();
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));
    auto wrong = pp;
    std::swap(wrong.core.commitment.vector_g[0], wrong.core.commitment.vector_g[1]);
    EXPECT_THROW(knowledge::initialize_proof(wrong), std::invalid_argument);
    EXPECT_THROW(knowledge::prove(wrong, statement, witness), std::invalid_argument);
    EXPECT_FALSE(knowledge::verify(wrong, statement, valid));
    wrong = pp;
    wrong.range.circuit.norm.vector_g.pop_back();
    EXPECT_FALSE(knowledge::verify(wrong, statement, valid));
    const auto other = knowledge::setup_bp_plus_plus(NID_X9_62_prime256v1, 4, 2, 1, 1, 16);
    auto mixed = statement;
    mixed.bases[0][0] = other.core.selection.g;
    EXPECT_FALSE(knowledge::verify(pp, mixed, valid));
    EXPECT_THROW(knowledge::prove(pp, mixed, witness), std::invalid_argument);
    changed = valid;
    changed.core.f = ZnElement(other.core.selection.ring_ctx, valid.core.f.value);
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));
    changed = valid;
    changed.core.p = other.core.selection.g;
    EXPECT_THROW(knowledge::aggregate_weights(pp, statement, changed), std::invalid_argument);
    changed = valid;
    changed.core.evaluations.back().equality_proof.a = ZnElement();
    EXPECT_FALSE(knowledge::verify(pp, statement, changed));

    auto opening = witness;
    opening.openings[0][0] = other.core.selection.ring_ctx->get_one();
    EXPECT_THROW(knowledge::prove(pp, statement, opening), std::invalid_argument);
    witness.indices.back() = 3;
    EXPECT_THROW(knowledge::prove(pp, statement, witness), std::invalid_argument);
}

} // namespace
