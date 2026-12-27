#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <cstdint>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <taihang/zkp/k_out_of_n_protocols/homogeneous_koon_proof.hpp>

namespace {

using namespace taihang;
namespace homogeneous = taihang::zkp::koon::homogeneous;
namespace linear_binary = taihang::zkp::nizk::linear_binary_vector;
namespace logarithmic_binary = taihang::zkp::nizk::logarithmic_binary_vector;
namespace inner_product = taihang::zkp::range_proofs::inner_product;

homogeneous::Witness make_witness(const homogeneous::PublicParameters& pp) {
    homogeneous::Witness witness;

    // Reverse the order of the selected positions.
    // The powers of e follow the witness order
    // even though the public commitments are indexed from zero.
    for (std::size_t i = 0; i < pp.threshold; ++i) {
        witness.indices.push_back(pp.statement_count - 1 - i);
        witness.values.emplace_back(pp.ring_ctx, BigInt(uint64_t{i + 3}));
        witness.randomness.emplace_back(pp.ring_ctx, BigInt(uint64_t{i + 11}));
    }
    return witness;
}

homogeneous::Statement make_statement(const homogeneous::PublicParameters& pp,
                                      const homogeneous::Witness& witness) {
    homogeneous::Statement statement{pp.vector_g};

    // Supply openings for k positions only.
    // The other n-k commitments remain public inputs to the index polynomials.
    for (std::size_t i = 0; i < pp.threshold; ++i) {
        statement.commitments[witness.indices[i]] =
            ec_point_msm(pp.g, witness.randomness[i], pp.h, witness.values[i]);
    }
    return statement;
}

class HomogeneousKoonProofTest : public ::testing::Test {
protected:
    HomogeneousKoonProofTest()
        : pp(homogeneous::setup(NID_X9_62_prime256v1, 8, 3)),
          witness(make_witness(pp)), statement(make_statement(pp, witness)) {}

    homogeneous::Proof empty_proof() const {
        return homogeneous::initialize_proof(pp);
    }

    homogeneous::PublicParameters pp;
    homogeneous::Witness witness;
    homogeneous::Statement statement;
};

TEST_F(HomogeneousKoonProofTest, SetupCreatesDistinctDeterministicBases) {
    EXPECT_EQ(pp.curve_id, NID_X9_62_prime256v1);
    EXPECT_EQ(pp.statement_count, 8U);
    EXPECT_EQ(pp.threshold, 3U);
    EXPECT_EQ(pp.index_bits, 3U);
    ASSERT_EQ(pp.vector_g.size(), pp.statement_count);
    ASSERT_EQ(pp.vector_h.size(), pp.statement_count);
    ASSERT_EQ(pp.index_g.size(), pp.threshold * pp.index_bits);
    EXPECT_EQ(pp.ring_ctx->modulus, pp.group_ctx->order);
    const auto repeated = homogeneous::setup(pp.curve_id, pp.statement_count, pp.threshold);
    for (ECPoint homogeneous::PublicParameters::* const member :
         {&homogeneous::PublicParameters::g,
          &homogeneous::PublicParameters::h,
          &homogeneous::PublicParameters::u,
          &homogeneous::PublicParameters::inner_product_u}) {
        EXPECT_EQ((pp.*member).group_ctx, pp.group_ctx.get());
        EXPECT_FALSE((pp.*member).is_at_infinity());
        EXPECT_EQ((pp.*member).to_bytes(), (repeated.*member).to_bytes());
    }
    for (std::vector<ECPoint> homogeneous::PublicParameters::* const member :
         {&homogeneous::PublicParameters::vector_g,
          &homogeneous::PublicParameters::vector_h,
          &homogeneous::PublicParameters::index_g}) {
        const std::vector<ECPoint>& generators = pp.*member;
        for (std::size_t i = 0; i < generators.size(); ++i) {
            EXPECT_EQ(generators[i].group_ctx, pp.group_ctx.get());
            EXPECT_FALSE(generators[i].is_at_infinity());
            EXPECT_EQ(generators[i].to_bytes(), (repeated.*member)[i].to_bytes());
        }
        EXPECT_NE(generators[0], generators[1]);
    }
    EXPECT_NE(pp.g, pp.h);
    EXPECT_NE(pp.u, pp.inner_product_u);
    EXPECT_NE(pp.vector_g[0], pp.vector_h[0]);
    EXPECT_NE(pp.vector_g[0], pp.index_g[0]);
}

TEST_F(HomogeneousKoonProofTest, AcceptsValidProofAndExpectedSize) {
    const homogeneous::Proof proof = homogeneous::prove(pp, statement, witness);
    EXPECT_TRUE(homogeneous::verify(pp, statement, proof));
    // Each of the k indices contributes m bit responses.
    // The correction terms have already been summed across indices
    // and require only m points per list.
    EXPECT_EQ(proof.linear_binary.f.size(), pp.threshold * pp.index_bits);
    EXPECT_EQ(proof.c_c.size(), pp.index_bits);
    EXPECT_EQ(proof.c_p.size(), pp.index_bits);
    EXPECT_EQ(proof.logarithmic_binary.inner_product.left.size(), pp.index_bits);
    std::stringstream stream;
    stream << proof;
    EXPECT_EQ(stream.str().size(), 3 * sizeof(std::uint64_t) +
        (8 + 4 * pp.index_bits) * pp.group_ctx->get_point_byte_len() +
        (pp.threshold * pp.index_bits + 10) * pp.ring_ctx->element_byte_len);
}

TEST_F(HomogeneousKoonProofTest, FreshMasksProduceDifferentValidProofs) {
    const homogeneous::Proof first = homogeneous::prove(pp, statement, witness);
    const homogeneous::Proof second = homogeneous::prove(pp, statement, witness);
    EXPECT_NE(first.b, second.b);
    EXPECT_NE(first.p, second.p);
    EXPECT_NE(first, second);
    EXPECT_TRUE(homogeneous::verify(pp, statement, first));
    EXPECT_TRUE(homogeneous::verify(pp, statement, second));
}

TEST_F(HomogeneousKoonProofTest, SupportsUnsortedNoncontiguousAndBoundaryIndices) {
    homogeneous::Witness changed = witness;
    changed.indices = {7, 0, 3};
    const homogeneous::Statement public_input = make_statement(pp, changed);
    EXPECT_TRUE(homogeneous::verify(
        pp, public_input, homogeneous::prove(pp, public_input, changed)));
    std::swap(changed.indices[0], changed.indices[2]);
    std::swap(changed.values[0], changed.values[2]);
    std::swap(changed.randomness[0], changed.randomness[2]);
    EXPECT_TRUE(homogeneous::verify(
        pp, public_input, homogeneous::prove(pp, public_input, changed)));
}

TEST_F(HomogeneousKoonProofTest, AcceptsZeroAndModularBoundaryOpenings) {
    homogeneous::Witness changed = witness;
    changed.values[0] = pp.ring_ctx->get_zero();
    changed.randomness[0] = pp.ring_ctx->get_zero();
    changed.values[1] = ZnElement(pp.ring_ctx, pp.ring_ctx->modulus - kBigIntOne);
    changed.randomness[1] = changed.values[1];
    const homogeneous::Statement public_input = make_statement(pp, changed);
    EXPECT_TRUE(public_input.commitments[changed.indices[0]].is_at_infinity());
    EXPECT_TRUE(homogeneous::verify(
        pp, public_input, homogeneous::prove(pp, public_input, changed)));
}

TEST_F(HomogeneousKoonProofTest, RejectsWrongValuesAndRandomness) {
    for (std::size_t i = 0; i < pp.threshold; ++i) {
        homogeneous::Witness wrong = witness;
        wrong.values[i] += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, homogeneous::prove(pp, statement, wrong)));
        wrong = witness;
        wrong.randomness[i] += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, homogeneous::prove(pp, statement, wrong)));
    }
}

TEST_F(HomogeneousKoonProofTest, RejectsUnknownOpeningAtSelectedIndex) {
    homogeneous::Witness wrong = witness;
    wrong.indices[0] = 0;
    EXPECT_FALSE(homogeneous::verify(pp, statement, homogeneous::prove(pp, statement, wrong)));
}

TEST_F(HomogeneousKoonProofTest, BindsEveryPublicCommitmentAndItsOrder) {
    const homogeneous::Proof proof = homogeneous::prove(pp, statement, witness);
    for (std::size_t j = 0; j < pp.statement_count; ++j) {
        homogeneous::Statement changed = statement;
        changed.commitments[j] = changed.commitments[j] + pp.h;
        EXPECT_FALSE(homogeneous::verify(pp, changed, proof));
    }
    homogeneous::Statement changed = statement;
    std::swap(changed.commitments[0], changed.commitments[1]);
    EXPECT_FALSE(homogeneous::verify(pp, changed, proof));
    changed = statement;
    changed.commitments[witness.indices[0]] = changed.commitments[witness.indices[0]] + pp.u;
    EXPECT_FALSE(homogeneous::verify(pp, changed, homogeneous::prove(pp, changed, witness)));
}

TEST_F(HomogeneousKoonProofTest, BindsAssociatedContext) {
    const homogeneous::Proof proof = homogeneous::prove(pp, statement, witness, "session-a");
    EXPECT_TRUE(homogeneous::verify(pp, statement, proof, "session-a"));
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof, "session-b"));
}

TEST_F(HomogeneousKoonProofTest, BindsScalarBasesAndAllGeneratorOrders) {
    const homogeneous::Proof proof = homogeneous::prove(pp, statement, witness);
    for (ECPoint homogeneous::PublicParameters::* const member :
         {&homogeneous::PublicParameters::g,
          &homogeneous::PublicParameters::h,
          &homogeneous::PublicParameters::u,
          &homogeneous::PublicParameters::inner_product_u}) {
        homogeneous::PublicParameters changed = pp;
        changed.*member = changed.*member + pp.vector_g[0];
        EXPECT_FALSE(homogeneous::verify(changed, statement, proof));
    }

    // The index basis is ordered by witness and bit position.
    // The two indication bases are ordered by public commitment.
    for (std::vector<ECPoint> homogeneous::PublicParameters::* const member :
         {&homogeneous::PublicParameters::vector_g,
          &homogeneous::PublicParameters::vector_h,
          &homogeneous::PublicParameters::index_g}) {
        homogeneous::PublicParameters changed = pp;
        std::swap((changed.*member)[0], (changed.*member)[1]);
        EXPECT_FALSE(homogeneous::verify(changed, statement, proof));
    }
}

TEST_F(HomogeneousKoonProofTest, RejectsTamperedCommitmentsAndOuterResponses) {
    const homogeneous::Proof valid = homogeneous::prove(pp, statement, witness);
    for (ECPoint homogeneous::Proof::* const member :
         {&homogeneous::Proof::b,
          &homogeneous::Proof::p}) {
        homogeneous::Proof proof = valid;
        proof.*member = proof.*member + pp.u;
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    for (std::vector<ECPoint> homogeneous::SelectionProof::* const member :
         {&homogeneous::Proof::c_c,
          &homogeneous::Proof::c_p}) {
        for (std::size_t degree = 0; degree < pp.index_bits; ++degree) {
            homogeneous::Proof proof = valid;
            (proof.*member)[degree] = (proof.*member)[degree] + pp.u;
            EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
        }
    }
    for (ZnElement homogeneous::Proof::* const member :
         {&homogeneous::Proof::z_g,
          &homogeneous::Proof::z_h,
          static_cast<ZnElement homogeneous::Proof::*>(&homogeneous::Proof::z_p)}) {
        homogeneous::Proof proof = valid;
        proof.*member += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
}

TEST_F(HomogeneousKoonProofTest, BindsBothPolynomialCommitmentsBeforeEvaluation) {
    // The changes to the constant terms cancel at a fixed x.
    // In Figure 4 both correction terms enter the Fiat-Shamir input before x.
    const homogeneous::Proof valid = homogeneous::prove(pp, statement, witness);
    homogeneous::Proof proof = valid;
    proof.c_p[0] = proof.c_p[0] + pp.u;
    proof.z_p += pp.ring_ctx->get_one();
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    proof = valid;
    proof.c_c[0] = proof.c_c[0] + pp.g;
    proof.z_g -= pp.ring_ctx->get_one();
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
}

TEST_F(HomogeneousKoonProofTest, RejectsTamperedLinearBinaryProof) {
    const homogeneous::Proof valid = homogeneous::prove(pp, statement, witness);
    for (ECPoint linear_binary::Proof::* const member :
         {&linear_binary::Proof::a,
          &linear_binary::Proof::c,
          &linear_binary::Proof::d}) {
        homogeneous::Proof proof = valid;
        proof.linear_binary.*member = proof.linear_binary.*member + pp.u;
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    for (ZnElement linear_binary::Proof::* const member :
         {&linear_binary::Proof::z_a,
          &linear_binary::Proof::z_c}) {
        homogeneous::Proof proof = valid;
        proof.linear_binary.*member += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    for (std::size_t i = 0; i < pp.index_g.size(); ++i) {
        homogeneous::Proof proof = valid;
        proof.linear_binary.f[i] += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
}

TEST_F(HomogeneousKoonProofTest, RejectsTamperedLogarithmicBinaryProof) {
    const homogeneous::Proof valid = homogeneous::prove(pp, statement, witness);
    for (ECPoint logarithmic_binary::Proof::* const member :
         {&logarithmic_binary::Proof::a,
          &logarithmic_binary::Proof::t1,
          &logarithmic_binary::Proof::t2}) {
        homogeneous::Proof proof = valid;
        proof.logarithmic_binary.*member = proof.logarithmic_binary.*member + pp.u;
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    for (ZnElement logarithmic_binary::Proof::* const member :
         {&logarithmic_binary::Proof::t,
          &logarithmic_binary::Proof::tau,
          &logarithmic_binary::Proof::mu}) {
        homogeneous::Proof proof = valid;
        proof.logarithmic_binary.*member += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    for (std::vector<ECPoint> inner_product::Proof::* const member :
         {&inner_product::Proof::left,
          &inner_product::Proof::right}) {
        homogeneous::Proof proof = valid;
        (proof.logarithmic_binary.inner_product.*member)[0] =
            (proof.logarithmic_binary.inner_product.*member)[0] + pp.u;
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    for (ZnElement inner_product::Proof::* const member :
         {&inner_product::Proof::a,
          &inner_product::Proof::b}) {
        homogeneous::Proof proof = valid;
        proof.logarithmic_binary.inner_product.*member += pp.ring_ctx->get_one();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
}

TEST_F(HomogeneousKoonProofTest, RejectsSplicedSubproofFromAnotherExecution) {
    const homogeneous::Proof first = homogeneous::prove(pp, statement, witness);
    const homogeneous::Proof second = homogeneous::prove(pp, statement, witness);
    // Keep the outer proof fixed while exchanging one of the two bit proofs.
    // Both must use the commitments of the same execution.
    homogeneous::Proof proof = first;
    proof.linear_binary = second.linear_binary;
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    proof = first;
    proof.logarithmic_binary = second.logarithmic_binary;
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
}

TEST_F(HomogeneousKoonProofTest, ReusesTheLinearCommitmentsInTheRangeTranscript) {
    const std::string context("a\0b", 3);
    const auto proof = homogeneous::prove(pp, statement, witness, context);
    std::ostringstream direct, cached, encoded, reconstructed;
    std::string commitments;
    homogeneous::detail::append_first(direct, pp, statement, proof, context);
    homogeneous::detail::append_first(cached, pp, statement, proof, context, &commitments);
    EXPECT_EQ(cached.str(), direct.str());

    encoded << proof.linear_binary;
    reconstructed << commitments;
    linear_binary::detail::write_responses(reconstructed, proof.linear_binary);
    EXPECT_EQ(reconstructed.str(), encoded.str());
}

TEST_F(HomogeneousKoonProofTest, ReconstructsTheNormalizedCommitmentFromTheIndexPolynomials) {
    namespace selection = homogeneous::detail;
    // Fix the challenges for the three selected indices and check V independently
    // of either range proof. The weights of the values are 1, z and z^2.
    const ZnElement z(pp.ring_ctx, BigInt(std::uint64_t{5}));
    const ZnElement x(pp.ring_ctx, BigInt(std::uint64_t{7}));
    const std::vector<ZnElement> weights{pp.ring_ctx->get_one(), z, z * z};
    auto proof = selection::initialize(pp);
    auto state = selection::commit(pp, statement, witness, proof);
    selection::correct(pp, statement, weights, state, proof, selection::Aggregation::Range);
    const auto gamma = selection::respond(
        pp, witness, std::move(state), weights, x, proof, "selection");

    selection::Aggregate aggregate;
    ASSERT_TRUE(selection::valid(pp, statement, proof));
    ASSERT_TRUE(selection::verify_and_aggregate(
        pp, statement, proof, weights, x, selection::Aggregation::Range, aggregate, "selection"));
    const auto value = witness.values[0] + z * witness.values[1] + z * z * witness.values[2];
    EXPECT_EQ(ec_point_msm(aggregate.points, aggregate.scalars), pp.g * gamma + pp.h * value);

    // Include a nonzero prefix as in Eq. (25) of Bulletproofs++. Scaling
    // Equation (8) must leave Equation (9) and the existing terms unchanged.
    const auto one = pp.ring_ctx->get_one();
    std::vector<ZnElement> powers{one};
    for (std::size_t d = 0; d < pp.index_bits; ++d) {
        powers.push_back(powers.back() * x);
    }
    const auto factor = z / powers.back();
    std::vector<const ECPoint*> points{&pp.u};
    std::vector<ZnElement> scalars{one};
    ASSERT_TRUE(selection::verify_and_append(
        pp, statement, proof, weights, powers, &factor, points, scalars));
    EXPECT_EQ(ec_point_msm(points, scalars), pp.u + (pp.g * gamma + pp.h * value) * z);

    points.resize(1);
    scalars.resize(1);
    const Zn other(pp.ring_ctx->modulus);
    const auto foreign = other.get_one();
    EXPECT_FALSE(selection::verify_and_append(
        pp, statement, proof, weights, {one}, &factor, points, scalars));
    EXPECT_FALSE(selection::verify_and_append(
        pp, statement, proof, {one, z, foreign}, powers, &factor, points, scalars));
    EXPECT_FALSE(selection::verify_and_append(
        pp, statement, proof, weights, powers, &foreign, points, scalars));

    // If z_p is incorrect, Equation (9) fails even with a zero factor on G.
    proof.z_p += one;
    const auto zero = pp.ring_ctx->get_zero();
    EXPECT_FALSE(selection::verify_and_append(
        pp, statement, proof, weights, powers, &zero, points, scalars));
    ASSERT_EQ(points.size(), 1u);
    ASSERT_EQ(scalars.size(), 1u);
    EXPECT_EQ(points.front(), &pp.u);
    EXPECT_EQ(scalars.front(), one);
}

TEST_F(HomogeneousKoonProofTest, ChecksArithmeticContextsBeforeSelection) {
    const auto other = homogeneous::setup(pp.curve_id, pp.statement_count, pp.threshold);
    const auto proof = homogeneous::prove(pp, statement, witness);
    auto invalid = statement;
    invalid.commitments.front() = other.vector_g.front();
    EXPECT_FALSE(homogeneous::verify(pp, invalid, proof));
    EXPECT_THROW(homogeneous::prove(pp, invalid, witness), std::invalid_argument);

    auto changed = proof;
    changed.c_c.front() = other.g;
    EXPECT_FALSE(homogeneous::verify(pp, statement, changed));
    changed = proof;
    changed.z_h = ZnElement();
    EXPECT_FALSE(homogeneous::verify(pp, statement, changed));
    changed = proof;
    changed.z_g = ZnElement();
    EXPECT_FALSE(homogeneous::verify(pp, statement, changed));
    witness.randomness.front() = other.ring_ctx->get_one();
    EXPECT_THROW(homogeneous::prove(pp, statement, witness), std::invalid_argument);
}

TEST_F(HomogeneousKoonProofTest, RejectsMalformedProofAndStatementDimensions) {
    const homogeneous::Proof valid = homogeneous::prove(pp, statement, witness);
    homogeneous::Statement changed = statement;
    changed.commitments.pop_back();
    EXPECT_FALSE(homogeneous::verify(pp, changed, valid));
    changed = statement;
    changed.commitments.push_back(pp.u);
    EXPECT_FALSE(homogeneous::verify(pp, changed, valid));
    for (std::vector<ECPoint> homogeneous::SelectionProof::* const member :
         {&homogeneous::Proof::c_c,
          &homogeneous::Proof::c_p}) {
        homogeneous::Proof proof = valid;
        (proof.*member).pop_back();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
        proof = valid;
        (proof.*member).push_back(pp.u);
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
    homogeneous::Proof proof = valid;
    proof.linear_binary.f.pop_back();
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    proof = valid;
    proof.linear_binary.f.push_back(pp.ring_ctx->get_zero());
    EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    for (std::vector<ECPoint> inner_product::Proof::* const member :
         {&inner_product::Proof::left,
          &inner_product::Proof::right}) {
        proof = valid;
        (proof.logarithmic_binary.inner_product.*member).pop_back();
        EXPECT_FALSE(homogeneous::verify(pp, statement, proof));
    }
}

TEST_F(HomogeneousKoonProofTest, RejectsMalformedParameterDimensions) {
    const homogeneous::Proof proof = homogeneous::prove(pp, statement, witness);
    for (std::size_t homogeneous::PublicParameters::* const member :
         {&homogeneous::PublicParameters::statement_count,
          &homogeneous::PublicParameters::threshold,
          &homogeneous::PublicParameters::index_bits}) {
        homogeneous::PublicParameters changed = pp;
        changed.*member = 0;
        EXPECT_FALSE(homogeneous::verify(changed, statement, proof));
    }
    homogeneous::PublicParameters changed = pp;
    changed.threshold = pp.statement_count + 1;
    EXPECT_FALSE(homogeneous::verify(changed, statement, proof));
    changed = pp;
    changed.threshold = 2;
    EXPECT_FALSE(homogeneous::verify(changed, statement, proof));
    for (std::vector<ECPoint> homogeneous::PublicParameters::* const member :
         {&homogeneous::PublicParameters::vector_g,
          &homogeneous::PublicParameters::vector_h,
          &homogeneous::PublicParameters::index_g}) {
        changed = pp;
        (changed.*member).pop_back();
        EXPECT_FALSE(homogeneous::verify(changed, statement, proof));
    }
}

TEST_F(HomogeneousKoonProofTest, SerializationRoundTrip) {
    const homogeneous::Proof proof = homogeneous::prove(pp, statement, witness, "round-trip");
    std::stringstream stream;
    stream << proof;
    homogeneous::Proof decoded = empty_proof();
    stream >> decoded;
    ASSERT_TRUE(stream);
    EXPECT_EQ(decoded, proof);
    EXPECT_TRUE(homogeneous::verify(pp, statement, decoded, "round-trip"));
}

TEST_F(HomogeneousKoonProofTest, DeserializationRejectsTruncationAcrossEveryField) {
    std::stringstream stream;
    stream << homogeneous::prove(pp, statement, witness);
    const std::string encoded = stream.str();
    // Include truncations inside each of the two bit proofs.
    for (std::size_t size = 0; size < encoded.size(); ++size) {
        std::istringstream input(encoded.substr(0, size));
        homogeneous::Proof decoded = empty_proof();
        input >> decoded;
        ASSERT_TRUE(input.fail()) << "Truncation size: " << size;
    }
}

TEST_F(HomogeneousKoonProofTest, DeserializationRejectsAllUnexpectedVectorCounts) {
    std::stringstream stream;
    stream << homogeneous::prove(pp, statement, witness);
    const std::string encoded = stream.str();
    const std::size_t point_size = pp.group_ctx->get_point_byte_len();
    const std::size_t scalar_size = pp.ring_ctx->element_byte_len;

    // Locate the three counts in order.
    // They specify k*m bit responses, m terms in each correction list and m inner-product rounds.
    const std::size_t linear_count = 5 * point_size;
    const std::size_t polynomial_count = linear_count + sizeof(std::uint64_t) +
        (pp.index_g.size() + 2) * scalar_size;
    const std::size_t inner_count = polynomial_count + sizeof(std::uint64_t) +
        (2 * pp.index_bits + 3) * point_size + 6 * scalar_size;
    // For n = 8 and k = 3 the lengths are 9, 3 and 3, including the embedded proof.
    EXPECT_EQ(encoded.substr(linear_count, 8), std::string("\x09\0\0\0\0\0\0\0", 8));
    EXPECT_EQ(encoded.substr(polynomial_count, 8), std::string("\x03\0\0\0\0\0\0\0", 8));
    EXPECT_EQ(encoded.substr(inner_count, 8), std::string("\x03\0\0\0\0\0\0\0", 8));
    for (const std::size_t offset : {linear_count, polynomial_count, inner_count}) {
        for (const std::uint64_t count : {std::uint64_t{0},
                                          std::numeric_limits<std::uint64_t>::max()}) {
            std::string invalid = encoded;
            invalid.replace(offset, sizeof(count), reinterpret_cast<const char*>(&count),
                sizeof(count));
            std::istringstream input(invalid);
            homogeneous::Proof decoded = empty_proof();
            input >> decoded;
            EXPECT_TRUE(input.fail());
            EXPECT_EQ(decoded.c_c.size(), pp.index_bits);
            EXPECT_EQ(decoded.c_p.size(), pp.index_bits);
        }
    }
}

TEST_F(HomogeneousKoonProofTest, DeserializationRejectsNonCanonicalResponseScalars) {
    std::stringstream stream;
    stream << homogeneous::prove(pp, statement, witness);
    const std::string encoded = stream.str();
    const std::vector<uint8_t> modulus = pp.ring_ctx->modulus.to_bytes();
    const std::size_t point_size = pp.group_ctx->get_point_byte_len();
    const std::size_t scalar_size = pp.ring_ctx->element_byte_len;
    const std::size_t linear_start = 5 * point_size + sizeof(std::uint64_t);
    const std::size_t outer_start = linear_start + (pp.index_g.size() + 2) * scalar_size +
        sizeof(std::uint64_t) + 2 * pp.index_bits * point_size;
    for (const std::size_t offset : {linear_start, outer_start, outer_start + scalar_size,
                              outer_start + 2 * scalar_size, encoded.size() - scalar_size}) {
        std::string invalid = encoded;
        invalid.replace(offset, modulus.size(),
                        reinterpret_cast<const char*>(modulus.data()), modulus.size());
        std::istringstream input(invalid);
        homogeneous::Proof decoded = empty_proof();
        input >> decoded;
        EXPECT_TRUE(input.fail());
    }
}

TEST(HomogeneousKoonProofStandaloneTest, HandlesSmallCountsAndThresholdBoundaries) {
    for (const std::pair<std::size_t, std::size_t>& dimensions :
         {std::pair<std::size_t, std::size_t>{2U, 1U}, {2U, 2U}, {4U, 1U}, {4U, 4U},
          {8U, 1U}, {8U, 8U}, {16U, 5U}}) {
        const std::size_t count = dimensions.first;
        const std::size_t threshold = dimensions.second;
        const auto pp = homogeneous::setup(NID_X9_62_prime256v1, count, threshold);
        const homogeneous::Witness witness = make_witness(pp);
        const homogeneous::Statement statement = make_statement(pp, witness);
        EXPECT_TRUE(homogeneous::verify(pp, statement, homogeneous::prove(pp, statement, witness)))
            << "n=" << count << ", k=" << threshold;
    }
}

TEST_F(HomogeneousKoonProofTest, RejectsInvalidSetupAndWitnessContracts) {
    for (const std::size_t count : {0U, 1U, 3U}) {
        EXPECT_THROW(homogeneous::setup(pp.curve_id, count, 1), std::invalid_argument);
    }
    EXPECT_THROW(homogeneous::setup(pp.curve_id, 8, 0), std::invalid_argument);
    EXPECT_THROW(homogeneous::setup(pp.curve_id, 8, 9), std::invalid_argument);
    homogeneous::Witness wrong = witness;
    wrong.indices.pop_back();
    EXPECT_THROW(homogeneous::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.values.pop_back();
    EXPECT_THROW(homogeneous::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.randomness.pop_back();
    EXPECT_THROW(homogeneous::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.indices[0] = pp.statement_count;
    EXPECT_THROW(homogeneous::prove(pp, statement, wrong), std::invalid_argument);
    wrong = witness;
    wrong.indices[0] = wrong.indices[1];
    EXPECT_THROW(homogeneous::prove(pp, statement, wrong), std::invalid_argument);
    homogeneous::Statement changed = statement;
    changed.commitments.pop_back();
    EXPECT_THROW(homogeneous::prove(pp, changed, witness), std::invalid_argument);
}

} // namespace
