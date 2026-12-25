#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <algorithm>
#include <cstdint>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <taihang/zkp/range_proofs/aggregate_range_proof.hpp>

namespace {

using namespace taihang;
namespace range = taihang::zkp::range_proofs::aggregate_range;

class AggregateRangeProofTest : public ::testing::Test {
protected:
    // Three eight-bit values give 24 occupied coordinates and eight padding bits.
    // The weights 1, 7, 49 apply only to the three values.
    AggregateRangeProofTest()
        : pp(range::setup(NID_X9_62_prime256v1, 8, 3)),
          witness{{ZnElement(pp.ring_ctx, BigInt(uint64_t{0})),
                    ZnElement(pp.ring_ctx, BigInt(uint64_t{17})),
                    ZnElement(pp.ring_ctx, BigInt(uint64_t{255}))}, pp.ring_ctx->gen_random()},
          statement{pp.g * witness.randomness,
                    {pp.ring_ctx->get_one(), ZnElement(pp.ring_ctx, BigInt(uint64_t{7})),
                     ZnElement(pp.ring_ctx, BigInt(uint64_t{49}))}} {
        for (std::size_t j = 0; j < 3; ++j) {
            statement.aggregate = statement.aggregate + pp.h * (statement.weights[j] *
                witness.values[j]);
        }
    }
    range::Proof empty() const {
        return range::initialize_proof(pp);
    }
    range::PublicParameters pp;
    range::Witness witness;
    range::Statement statement;
};

TEST_F(AggregateRangeProofTest, ChecksDimensionsBeforeAllocation) {
    constexpr auto maximum = std::numeric_limits<std::size_t>::max();
    EXPECT_THROW(range::setup(pp.curve_id, 8, 0), std::invalid_argument);
    EXPECT_THROW(range::setup(pp.curve_id, 7, 3), std::invalid_argument);
    EXPECT_THROW(range::setup(pp.curve_id, 8, maximum), std::invalid_argument);
    EXPECT_THROW(range::setup(pp.curve_id, 1, maximum), std::invalid_argument);
    EXPECT_THROW(range::setup(pp.curve_id, 256, 1), std::invalid_argument);
    auto short_witness = witness;
    short_witness.values.pop_back();
    EXPECT_THROW(range::prove(pp, statement, short_witness), std::invalid_argument);
    auto invalid = pp;
    invalid.rounds = maximum;
    EXPECT_THROW(range::initialize_proof(invalid), std::invalid_argument);
    EXPECT_THROW(range::initialize_delayed_proof(invalid), std::invalid_argument);
    invalid = pp;
    invalid.group_ctx.reset();
    EXPECT_THROW(range::initialize_proof(invalid), std::invalid_argument);
}

TEST_F(AggregateRangeProofTest, ChecksTheGeneratorsAndDelayedCommitments) {
    const auto other = range::setup(pp.curve_id, 8, 3);
    const auto proof = range::prove(pp, statement, witness);
    auto invalid = pp;
    invalid.vector_h.back() = other.h;
    EXPECT_THROW(range::prove(invalid, statement, witness), std::invalid_argument);
    EXPECT_FALSE(range::verify(invalid, statement, proof));

    auto delayed = range::initialize_delayed_proof(pp);
    delayed.a = other.g;
    EXPECT_THROW(range::delayed_weights(pp, delayed), std::invalid_argument);
}

TEST_F(AggregateRangeProofTest, AcceptsWeightedAggregateWithNonPowerOfTwoCount) {
    EXPECT_EQ(pp.vector_length, 32U);
    EXPECT_TRUE(range::verify(pp, statement, range::prove(pp, statement, witness)));
}

TEST_F(AggregateRangeProofTest, SelectedTermsGiveTheSameEquationAsTheExplicitAggregate) {
    const ZnElement y(pp.ring_ctx, BigInt(uint64_t{3}));
    const ZnElement z(pp.ring_ctx, BigInt(uint64_t{7}));
    const ZnElement x(pp.ring_ctx, BigInt(uint64_t{11}));
    const auto& weights = statement.weights;
    auto proof = empty();
    auto state = range::detail::prepare(pp, witness.values, proof);
    auto poly = range::detail::commit(pp, std::move(state), weights, y, z, z * z, proof);
    range::detail::respond(pp, std::move(poly), witness.randomness, y, z, x, proof, "selection");
    ASSERT_TRUE(range::detail::valid_proof(pp, proof));
    ASSERT_TRUE(range::detail::verify_embedded(pp, {&statement.aggregate},
        {pp.ring_ctx->get_one()}, weights, y, z, x, proof, "selection"));

    // With G = x_1^m V, the coefficient of G must be batch*z^2 / x_1^m.
    const auto divisor = y * y * y;
    const auto g = statement.aggregate * divisor;
    const auto append = [&](const ZnElement& scale, auto& points, auto& scalars) {
        points.push_back(&g);
        scalars.push_back(scale);
        return true;
    };
    const auto check = [&](const ZnElement& denominator) {
        return range::detail::verify_selected(pp, append, weights, y, z, x, proof,
                                              "selection", &denominator);
    };
    EXPECT_TRUE(check(divisor));
    EXPECT_FALSE(check(y));
    EXPECT_FALSE(check(pp.ring_ctx->get_zero()));
    const Zn other(pp.ring_ctx->modulus);
    EXPECT_FALSE(check(other.get_one()));
    const auto reject = [&](const ZnElement& scale, auto& points, auto& scalars) {
        append(scale, points, scalars);
        return false;
    };
    EXPECT_FALSE(range::detail::verify_selected(pp, reject, weights, y, z, x, proof,
                                                "selection", &divisor));
}

TEST_F(AggregateRangeProofTest, AcceptsDelayedAggregateAndRecoversBridgeWeights) {
    const std::vector<ZnElement> randomness = gen_random_znelement_vector(pp.ring_ctx,
        pp.value_count);
    const range::DelayedProof proof = range::prove_delayed(pp, witness.values, randomness,
        "bridge");
    EXPECT_TRUE(range::verify_delayed(pp, proof, "bridge"));
    EXPECT_FALSE(range::verify_delayed(pp, proof, "wrong"));

    // Compute V independently as a weighted sum of individual commitments.
    const std::vector<ZnElement> weights = range::delayed_weights(pp, proof, "bridge");
    ECPoint aggregate = pp.group_ctx->get_infinity();
    for (std::size_t j = 0; j < pp.value_count; ++j) {
        aggregate = aggregate + (pp.g * randomness[j] + pp.h * witness.values[j]) * weights[j];
    }
    EXPECT_EQ(aggregate, proof.aggregate);
    EXPECT_FALSE(range::verify(pp, {proof.aggregate, weights}, proof));
}

TEST_F(AggregateRangeProofTest, DelayedSerializationRoundTripAndTruncation) {
    const std::vector<ZnElement> randomness = gen_random_znelement_vector(
        pp.ring_ctx, pp.value_count);
    const range::DelayedProof proof = range::prove_delayed(
        pp, witness.values, randomness);
    std::ostringstream output;
    output << proof;
    range::DelayedProof decoded{empty(), ECPoint(pp.group_ctx)};
    std::istringstream input(output.str());
    input >> decoded;
    ASSERT_TRUE(input);
    EXPECT_EQ(decoded, proof);
    EXPECT_TRUE(range::verify_delayed(pp, decoded));
    const std::string bytes = output.str();
    for (std::size_t length = 0; length < bytes.size(); length += 31) {
        decoded = {empty(), ECPoint(pp.group_ctx)};
        std::istringstream truncated(bytes.substr(0, length));
        truncated >> decoded;
        ASSERT_TRUE(truncated.fail());
    }
}

TEST_F(AggregateRangeProofTest, RejectsOutOfRangeValueAndWrongBlinding) {
    range::Witness wrong = witness;
    wrong.values[0] = ZnElement(pp.ring_ctx, BigInt(uint64_t{256}));
    range::Statement changed = statement;
    changed.aggregate = changed.aggregate + pp.h * wrong.values[0];
    EXPECT_FALSE(range::verify(pp, changed, range::prove(pp, changed, wrong)));
    const std::vector<ZnElement> randomness = gen_random_znelement_vector(pp.ring_ctx,
        pp.value_count);
    EXPECT_FALSE(range::verify_delayed(pp, range::prove_delayed(pp, wrong.values, randomness)));
    wrong = witness;
    wrong.randomness += pp.ring_ctx->get_one();
    EXPECT_FALSE(range::verify(pp, statement, range::prove(pp, statement, wrong)));
}

TEST_F(AggregateRangeProofTest, BindsWeightsContextAndAggregate) {
    const range::Proof proof = range::prove(pp, statement, witness, "a");
    EXPECT_TRUE(range::verify(pp, statement, proof, "a"));
    EXPECT_FALSE(range::verify(pp, statement, proof, "b"));
    // Keep V fixed while changing one public weight.
    // The verifier also requires each weight to be nonzero.
    range::Statement changed = statement;
    changed.weights[1] += pp.ring_ctx->get_one();
    EXPECT_FALSE(range::verify(pp, changed, proof, "a"));
    changed = statement;
    changed.weights[1] = pp.ring_ctx->get_zero();
    EXPECT_FALSE(range::verify(pp, changed, proof, "a"));
    changed = statement;
    changed.aggregate = changed.aggregate + pp.g;
    EXPECT_FALSE(range::verify(pp, changed, proof, "a"));
}

TEST_F(AggregateRangeProofTest, RejectsEveryOuterFieldTampering) {
    const range::Proof valid = range::prove(pp, statement, witness);
    for (ECPoint range::Proof::* member :
         {&range::Proof::a,
          &range::Proof::s,
          &range::Proof::t1,
          &range::Proof::t2}) {
        range::Proof proof = valid;
        proof.*member = proof.*member + pp.g;
        EXPECT_FALSE(range::verify(pp, statement, proof));
    }
    for (ZnElement range::Proof::* member :
         {&range::Proof::taux,
          &range::Proof::mu,
          &range::Proof::t}) {
        range::Proof proof = valid;
        proof.*member += pp.ring_ctx->get_one();
        EXPECT_FALSE(range::verify(pp, statement, proof));
    }
    range::Proof proof = valid;
    proof.inner_product.a += pp.ring_ctx->get_one();
    EXPECT_FALSE(range::verify(pp, statement, proof));
    proof = valid;
    proof.inner_product.left.pop_back();
    EXPECT_FALSE(range::verify(pp, statement, proof));
}

TEST_F(AggregateRangeProofTest, SerializationAndEveryTruncation) {
    const range::Proof proof = range::prove(pp, statement, witness);
    std::stringstream stream;
    stream << proof;
    range::Proof decoded = empty();
    stream >> decoded;
    ASSERT_TRUE(stream);
    EXPECT_EQ(proof, decoded);
    const std::string bytes = stream.str();
    for (std::size_t n = 0; n < bytes.size(); ++n) {
        std::istringstream input(bytes.substr(0, n));
        decoded = empty();
        input >> decoded;
        ASSERT_TRUE(input.fail());
    }
}

TEST_F(AggregateRangeProofTest, OrdinaryAndDelayedFormatsDifferByExactlyOnePoint) {
    const range::Proof ordinary = range::prove(pp, statement, witness);
    const std::vector<ZnElement> randomness = gen_random_znelement_vector(
        pp.ring_ctx, pp.value_count);
    const range::DelayedProof delayed = range::prove_delayed(
        pp, witness.values, randomness);
    std::ostringstream ordinary_bytes;
    std::ostringstream delayed_bytes;
    ordinary_bytes << ordinary;
    delayed_bytes << delayed;
    // V is public in the first statement and transmitted with the second proof.
    // Both encodings have the same number of inner-product rounds.
    EXPECT_EQ(delayed_bytes.str().size(), ordinary_bytes.str().size() +
        pp.g.to_bytes().size());
    EXPECT_TRUE(range::verify(pp, statement, ordinary));
    EXPECT_TRUE(range::verify_delayed(pp, delayed));
}

TEST(AggregateRangeProofStandaloneTest, HandlesSingleBitAndSingleValue) {
    const range::PublicParameters pp = range::setup(NID_X9_62_prime256v1, 1, 1);
    const range::DelayedProof proof = range::prove_delayed(pp, {pp.ring_ctx->get_one()},
        {pp.ring_ctx->get_zero()});
    EXPECT_TRUE(range::verify_delayed(pp, proof));
}

// The following tests exercise the scaled generators of the inner-product argument.
namespace ip = taihang::zkp::range_proofs::inner_product;

class ScaledInnerProductProofTest : public ::testing::Test {
protected:
    ScaledInnerProductProofTest()
        : pp(ip::setup(NID_X9_62_prime256v1, 8)),
          witness{gen_random_znelement_vector(pp.ring_ctx, pp.vector_length),
                   gen_random_znelement_vector(pp.ring_ctx, pp.vector_length)} {
    }

    ip::PublicParameters pp;
    ip::Witness witness;
};

TEST_F(ScaledInnerProductProofTest, MatchesTheStandaloneArgumentOnScaledBases) {
    // Compare the two realizations of H'_i and u' with the same public point P.
    auto scaled = pp;
    auto factors = gen_random_znelement_vector(pp.ring_ctx, pp.vector_length);
    const auto e = pp.ring_ctx->gen_random();
    auto product = pp.ring_ctx->get_zero();
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        scaled.h[i] = pp.h[i] * factors[i];
        product += witness.a[i] * witness.b[i];
    }
    scaled.u = pp.u * e;
    const ip::Statement statement{ec_point_msm(scaled.g, witness.a) +
                                  ec_point_msm(scaled.h, witness.b) + scaled.u * product};
    const std::string context("ipa\0test", 8);
    const auto original = ip::prove(scaled, statement, witness, context);
    const auto embedded = range::detail::prove_scaled_inner_product(
        pp, statement, witness, factors, e, context);
    EXPECT_EQ(embedded, original);
    EXPECT_TRUE(ip::verify(scaled, statement, embedded, context));
    std::ostringstream encoded, expected;
    ASSERT_TRUE(range::detail::verify_scaled_inner_product(
        pp, statement, original, factors, e, context, &encoded));
    range::detail::write_inner_product(expected, original);
    EXPECT_EQ(encoded.view(), expected.view());
}

TEST_F(ScaledInnerProductProofTest, AcceptsFactoredGeneratorsAndRejectsTampering) {
    std::vector<ZnElement> factors(pp.vector_length, pp.ring_ctx->get_one());
    ZnElement inner = pp.ring_ctx->get_zero();
    std::vector<ECPoint> points = pp.g;
    points.insert(points.end(), pp.h.begin(), pp.h.end());
    points.push_back(pp.u);
    std::vector<ZnElement> scalars = witness.a;

    // Multiply each b_i by its factor when constructing the expected point.
    // The proof instead applies these factors to the generators H_i.
    for (std::size_t i = 0; i < pp.vector_length; ++i) {
        factors[i] = ZnElement(pp.ring_ctx, BigInt(uint64_t{i + 2}));
        scalars.push_back(witness.b[i] * factors[i]);
        inner += witness.a[i] * witness.b[i];
    }
    const ZnElement u_factor(pp.ring_ctx, BigInt(uint64_t{11}));
    scalars.push_back(inner * u_factor);
    const ip::Statement statement{ec_point_msm(points, scalars)};
    ip::Proof proof = range::detail::prove_scaled_inner_product(
        pp, statement, witness, factors, u_factor, "factored-test");
    EXPECT_TRUE(range::detail::verify_scaled_inner_product(
        pp, statement, proof, factors, u_factor, "factored-test"));
    EXPECT_FALSE(range::detail::verify_scaled_inner_product(
        pp, statement, proof, factors, u_factor, "different-context"));
    EXPECT_FALSE(range::detail::verify_scaled_inner_product(
        pp, {statement.p + pp.g[0]}, proof, factors, u_factor, "factored-test"));
    EXPECT_FALSE(range::detail::verify_scaled_inner_product(
        pp, statement, proof, factors, u_factor + pp.ring_ctx->get_one(), "factored-test"));
    factors[0] += pp.ring_ctx->get_one();
    EXPECT_FALSE(range::detail::verify_scaled_inner_product(
        pp, statement, proof, factors, u_factor, "factored-test"));
    factors.pop_back();
    EXPECT_FALSE(range::detail::verify_scaled_inner_product(
        pp, statement, proof, factors, u_factor, "factored-test"));
}

TEST(ScaledInnerProductProofStandaloneTest, FactoredSingleElementAndZeroFactors) {
    const auto pp = ip::setup(NID_X9_62_prime256v1, 1);
    const ip::Witness witness{
        {ZnElement(pp.ring_ctx, BigInt(uint64_t{7}))},
        {ZnElement(pp.ring_ctx, BigInt(uint64_t{9}))}
    };
    for (const uint64_t value : {uint64_t{0}, uint64_t{5}}) {
        const ZnElement factor(pp.ring_ctx, BigInt(value));
        const ip::Statement statement{ec_point_msm(
            {pp.g[0], pp.h[0], pp.u},
            {witness.a[0],
             witness.b[0] * factor,
             witness.a[0] * witness.b[0] * factor})};
        const ip::Proof proof = range::detail::prove_scaled_inner_product(
            pp, statement, witness, {factor}, factor);
        EXPECT_TRUE(range::detail::verify_scaled_inner_product(
            pp, statement, proof, {factor}, factor));
    }
}

TEST_F(AggregateRangeProofTest, ChecksWeightsAndResponsesInThePrescribedRing) {
    auto proof = range::prove(pp, statement, witness);
    const auto other = range::setup(pp.curve_id, 8, 3);
    proof.taux = ZnElement(other.ring_ctx, proof.taux.value);
    EXPECT_FALSE(range::verify(pp, statement, proof));
    proof = range::prove(pp, statement, witness);
    witness.randomness = ZnElement(other.ring_ctx, witness.randomness.value);
    EXPECT_THROW(range::prove(pp, statement, witness), std::invalid_argument);
    statement.weights.front() = other.ring_ctx->get_one();
    EXPECT_FALSE(range::verify(pp, statement, proof));
}

} // namespace
