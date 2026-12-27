#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <algorithm>
#include <cstdint>
#include <limits>
#include <locale>
#include <sstream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include <taihang/zkp/range_proofs/aggregate_bullet_proof_plus_plus.hpp>

namespace {

using namespace taihang;
namespace range = zkp::range_proofs::aggregate_bulletproof_plus_plus;
namespace bpp = zkp::range_proofs::bulletproof_plus_plus;
constexpr int kCurve = NID_X9_62_prime256v1;

class AggregateBulletProofPlusPlusTest : public ::testing::Test {
protected:
    range::PublicParameters pp = range::setup(kCurve, 12, 3);
    const bpp::PublicParameters& p = pp.circuit;

    ZnElement scalar(std::uint64_t x) const { return ZnElement(p.ring_ctx, BigInt(x)); }

    range::Witness witness{{scalar(0), scalar(16), scalar(4095)}, scalar(9)};
    range::Statement statement{p.g * scalar(9) + p.h * scalar(16 * 3 + 4095 * 5),
                               {scalar(2), scalar(3), scalar(5)}};
    std::vector<ZnElement> randomness{scalar(3), scalar(7), scalar(11)};
};

TEST_F(AggregateBulletProofPlusPlusTest, IndependentP256PublicVector) {
    // A single commitment to 2*0 + 3*16 + 5*4095 with blinding factor 9.
    // The independent prover computes the error rows by polynomial interpolation.
    constexpr char bytes[] =
        "\x02\xf5\x7a\xd2\x6a\xc6\xe9\x24\x1a\xed\x21\x32\xd3\xff\x13\x22"
        "\x4e\xfc\x1c\x45\xa8\xc7\xa5\x1e\x0c\x39\xdd\x74\xb1\xd9\xb9\xf2"
        "\x49\x03\xfc\x2a\x94\x96\xba\xa7\xd7\x35\x0e\x85\x83\x93\x4c\xf3"
        "\x31\x67\x6f\x58\x7e\x07\x4b\x46\xe7\xbe\xce\x8e\x2d\x73\xc2\x8a"
        "\x3c\xe4\x03\x9e\x48\x6a\x33\x40\xf6\x78\x08\xb3\x9a\xb9\xd3\x49"
        "\xb3\x4e\xac\x5d\xaa\xdc\x9f\xc2\xd7\x98\x53\x33\xce\xad\xf4\x4d"
        "\x96\x76\xe1\x02\x08\x0c\xbe\xa8\x4b\x2b\x29\x3c\x6a\x0c\x73\xbc"
        "\xe5\xf0\x6b\xeb\x25\x69\xb6\x4d\x3e\x78\x58\xaf\xa3\x4b\xdf\xe8"
        "\x86\xbd\x87\xab\x02\x6d\xc1\x1e\xf7\x5c\xd2\x12\x83\xd4\xe8\xe7"
        "\x07\x18\xb5\xc0\xb0\xcc\xce\x6d\x88\xd5\xc7\x42\x14\xd5\x74\x2e"
        "\x2f\xae\xb8\x10\xb7\x03\x7e\xc3\xb0\xe4\x01\x4f\x01\xf6\xa0\xe8"
        "\x3a\x52\x95\xa9\x97\x3d\x58\xc5\x92\xf2\x94\x24\xa3\x0a\xca\xbf"
        "\x93\x94\xfa\x8a\x2e\x42\x03\x63\x36\x59\x7f\xb3\x25\x8f\x22\xf0"
        "\xe5\x35\xb8\xa2\x64\x1c\xd3\x08\x9e\x9e\x7a\xbc\xde\x45\xbc\xd8"
        "\xf4\x62\x19\x8e\xf6\x2c\xa2\x02\xe6\x2f\xdb\x6d\x9a\x24\x5b\xc3"
        "\xaa\x05\xae\x25\xcc\x94\x43\x70\x08\xb9\x50\xa5\x71\x06\x07\x42"
        "\xee\xd4\x5d\x36\x3e\x7a\x6c\x3c\x03\x33\xa3\x01\xbb\x88\x9c\x5f"
        "\x10\x95\x12\x1a\x31\x57\xec\x38\x1c\x01\xc0\x84\x1a\x74\xaf\xf9"
        "\x10\xab\xd9\x76\x2c\x8e\x09\x07\x61\x03\x25\x4f\x6e\xdd\xee\xcf"
        "\x7b\x41\x38\x98\xee\xf0\xd5\x19\x20\x9e\x6e\x57\x83\xd0\x8e\x9d"
        "\x48\xb8\xcf\x05\xac\xef\xfe\x1c\x64\x58\x22\x4d\x91\xa1\xe9\x5e"
        "\xc9\x52\x66\x98\x16\xf2\x42\x7f\x5e\x07\xbf\xa5\xa7\xdb\x3a\xe8"
        "\x98\xb3\x28\xd0\x59\xb7\x82\x02\xce\xe5\xee\x12\x94\xd7\xae\x6d"
        "\x7a\xff\xe3\x29\xbf\x45\x47\xed\x08\xcf\x1d\x07\xe7\x4c\x45\xa9"
        "\x82\x90\xff\x67\xd8\x60\xba\x82\xb6\xf7\xb0\xc0\xa1\x49\xda\xae"
        "\x56\x1d\x59\xb2\xf1\x77\xbb\xef\x8c\xdf\xfd\x30\x2d\xc7\x1b\x69"
        "\x5c\x37\x52\xef\x5d\xd0\x0b\x2f\xf6\xc0";
    const std::string encoding(bytes, sizeof(bytes) - 1);
    auto proof = range::initialize_proof(pp);
    std::istringstream input(encoding);
    ASSERT_TRUE(input >> proof);
    ASSERT_EQ(input.peek(), std::char_traits<char>::eof());
    EXPECT_TRUE(range::verify(pp, statement, proof, "cross"));
    EXPECT_FALSE(range::verify(pp, statement, proof, "other"));
    std::ostringstream output;
    output << proof;
    EXPECT_EQ(output.str(), encoding);
}

TEST_F(AggregateBulletProofPlusPlusTest, IndependentP256DelayedVector) {
    // Independent affine P-256 calculation with 12-bit values (0, 16, 4095)
    // and blindings (3, 7, 11).
    // Interpolate the error polynomial at 1,...,9.
    // The first 33 bytes encode V, computed after the first two commitments.
    constexpr char bytes[] =
        "\x03\xfb\x40\x63\xcd\x5e\x45\x45\xfb\x78\xe3\xbb\xbc\x45\x9b\xfa"
        "\x24\x1f\x67\x3c\xa3\x3b\x62\x31\x36\x83\xe1\x2b\x46\x9a\x30\x40"
        "\x33\x02\xf5\x7a\xd2\x6a\xc6\xe9\x24\x1a\xed\x21\x32\xd3\xff\x13"
        "\x22\x4e\xfc\x1c\x45\xa8\xc7\xa5\x1e\x0c\x39\xdd\x74\xb1\xd9\xb9"
        "\xf2\x49\x03\xfc\x2a\x94\x96\xba\xa7\xd7\x35\x0e\x85\x83\x93\x4c"
        "\xf3\x31\x67\x6f\x58\x7e\x07\x4b\x46\xe7\xbe\xce\x8e\x2d\x73\xc2"
        "\x8a\x3c\xe4\x03\xc1\x6c\x74\x2b\x6c\x9f\x17\xb4\x28\x52\x34\x1f"
        "\xb5\x0b\x1a\x2d\x7c\x89\x7c\x14\xe6\x97\x8f\x8c\x48\x08\xad\xe6"
        "\x8b\x21\x3a\x45\x02\x2f\x87\x3c\x70\xfa\x47\xec\xcf\xcc\xfb\x68"
        "\x51\x4a\x04\xb7\x63\x31\x13\xca\x73\xc5\xa7\xb8\x95\xce\x53\x19"
        "\x1b\x1a\xd1\xe5\x5c\x02\xd2\xfa\xd9\x23\x69\x8e\x5c\x6b\x4b\xca"
        "\x4d\x88\xb6\x53\x26\x83\xe2\x32\xc1\x3d\x5b\x9a\xb3\x6e\xf3\x8d"
        "\xf8\xa2\x2d\x1d\x1c\x3f\x02\x85\x93\x43\x53\x07\x1c\xc0\xf9\x76"
        "\x9d\x5f\xa7\xba\x34\x6b\xe8\x1a\x33\x5b\xa9\x34\xf7\x3d\x44\x16"
        "\x3f\xbf\x83\xda\xbf\xf4\x1e\x02\xa6\xa7\xb8\x27\xd2\x27\xa8\x14"
        "\x53\xcf\x5b\xa2\xc7\x5f\xc6\x4b\xe5\x40\x8d\xf5\x73\x2d\x09\x46"
        "\xfc\x13\xa9\x8b\xe6\x78\x4c\xd6\x02\xf5\x88\x4c\x1a\x04\x2a\xbe"
        "\x2f\x7c\xea\x6a\x13\x41\xd1\x68\x8f\xe0\x60\xf6\xa7\x38\x17\x94"
        "\x29\xd1\x29\x9f\x95\x4d\x07\xf3\xcd\x03\x4f\xe9\xd5\x51\xda\x0f"
        "\x3a\x2d\xad\x99\xa5\xc7\x64\xb3\x61\x3d\x9b\x91\xd7\x89\x90\x87"
        "\xa5\x24\x99\x68\xa4\xcc\xf1\x5a\x0d\xd8\x03\x1a\x7b\x91\x18\xc2"
        "\x20\x94\xf9\x58\x1f\xd2\x03\x6b\xb0\x85\x12\x94\x79\x67\xdc\x5f"
        "\x67\xa4\x27\xa6\xb9\xac\x56\x21\x51\xed\x74\xd3\xcc\x41\x8c\x81"
        "\x22\x95\xcd\x4d\xb9\x08\xbe\x4e\x4c\x6c\x5f\x3b\xf6\x64\x58\x36"
        "\x6a\xd4\x3a\xbb\xba\x52\xab\x46\x1d\xad\x1c\x64\x26\x6a\x34\xae"
        "\x41\x99\x26\xec\x50\x93\x55\x57\x19\xe6\x51\xd4\xf2\x20\xdd\x8e"
        "\xf1\x5c\xcd\x40\x84\x83\x9b\x44\xab\xd3\x51\xc1\x86\x80\xb3\x8c"
        "\xfd\x43\x17\x87\x42\xb9\xb5\x58\x56\x9b\x43\x4a\x66\xc5\x60\xd2"
        "\x8a\x2a\x86\x62\x5b\x01\x65\xf2\xe4\x34\x92";
    const std::string encoding(bytes, sizeof(bytes) - 1);
    auto proof = range::initialize_delayed_proof(pp);
    std::istringstream input(encoding);
    ASSERT_TRUE(input >> proof);
    ASSERT_EQ(input.peek(), std::char_traits<char>::eof());
    ASSERT_TRUE(range::verify_delayed(pp, proof, "cross"));
    EXPECT_FALSE(range::verify_delayed(pp, proof, "other"));

    const auto weights = range::delayed_weights(pp, proof, "cross");
    auto aggregate = p.group_ctx->get_infinity();
    for (std::size_t j = 0; j < weights.size(); ++j) {
        aggregate.add_inplace((p.g * randomness[j] + p.h * witness.values[j]) * weights[j]);
    }
    EXPECT_EQ(proof.aggregate, aggregate);
    std::ostringstream output;
    output << proof;
    EXPECT_EQ(output.str(), encoding);
}

TEST_F(AggregateBulletProofPlusPlusTest, IndependentP256PositiveVector) {
    // The two rows use (1, 16, 4095) and (0, 15, 4094).
    // The independent prover interpolates the folding commitments at gamma = 0 and 1.
    constexpr char bytes[] =
        "\x02\x81\x24\x7c\x3d\x01\x13\x20\x8e\xfc\xb5\x69\x82\xfa\x6f\xaa"
        "\x43\xc4\xee\xbc\xb7\xb4\xe3\x02\x4e\xea\xd7\x2d\xcb\x07\x58\x02"
        "\xbb\x03\x5f\x24\x70\x3a\xb1\xe5\xc5\x9f\x7a\xcf\x66\x3b\x96\x3b"
        "\xa1\x78\x4e\x72\x4e\x1b\xc8\xe4\x52\xed\x9a\x0f\xb8\x09\x60\x03"
        "\x4e\xda\x03\xac\x02\x28\xad\x5a\x3e\x1e\x04\x50\xda\xf8\xe5\x57"
        "\x87\xac\xe0\xd8\xe4\x5d\x57\x91\x7e\x05\x7c\x6f\x8d\x0c\x9b\x6e"
        "\x28\xa6\xb9\x02\x95\x86\xd2\x1b\x13\x05\x0e\x3a\x26\x1f\x6d\x9f"
        "\x30\x57\xd4\xf8\x73\x08\xda\x22\xa8\x04\xaa\x9b\x6e\x19\xc2\x71"
        "\xa3\x61\xf8\x75\x02\x64\x9a\xcc\x2e\x27\x36\x71\x9f\x07\xac\x9e"
        "\xd4\x63\xff\x2f\xda\x39\x61\xe8\x52\x58\x2d\xea\xff\xef\xa0\xb8"
        "\xcf\xec\xac\x3e\x24\x03\x7d\x91\x3c\x65\x28\x3d\x23\xaa\x66\xf9"
        "\xd0\xb8\x74\xba\xa3\xb9\xca\xd4\xcb\xdd\x6c\x5d\x62\x4f\x14\x39"
        "\xea\xe6\xeb\xcf\xcd\x11\x03\xa4\xfc\x7c\x99\x8f\xce\xdf\x3c\xb5"
        "\xd3\x4f\x49\x39\x29\xe2\x0d\xf8\x92\xcd\x0d\x43\x93\xb7\xa0\xf3"
        "\xe4\x7e\xb1\x4f\x07\x86\xc2\x03\xb2\x8e\x8c\x86\xd8\xd5\x13\x4c"
        "\xdf\x9c\xec\x62\xe5\xc8\xf6\x80\xc0\x39\x03\xad\xff\x59\xb0\x9c"
        "\x47\x50\xe0\xb6\x8a\x62\x67\x44\x02\xc6\xb7\x9b\x32\x33\x09\x97"
        "\x73\x23\x00\xf4\x37\x27\x8e\x27\xcb\x00\xfd\x29\x49\x29\xa1\x08"
        "\xf1\xec\x46\x6b\xd5\x45\xdf\xb8\x49\x02\x7b\xbe\x2f\xc8\xc1\xf4"
        "\x1a\xa4\x6d\x54\x29\xb4\xff\x78\x97\x98\xb6\x97\xc2\x0b\x27\x31"
        "\xf1\x09\xad\xe1\x79\x8f\xc1\xd0\xdd\xad\x1d\x3e\x68\xe1\x43\x6b"
        "\xf6\x15\xb7\x3f\x61\x97\x9f\xe4\x0a\xc1\x42\x36\x6d\xc3\x93\x4a"
        "\x0b\x35\x8b\xe2\x4a\xb7\xa6\x38\x2c\x7a\x1f\x26\xfb\x28\xe7\x1b"
        "\xe6\xb3\xa1\xf6\x3e\xf9\x81\x54\x75\xe6\xc6\x2d\x24\xdd\xab\xbf"
        "\xe4\x5e\xb5\xda\x09\xff\x3d\xd5\x4e\x60\x15\x8d\x23\x41\x11\xf7"
        "\xe5\x95\xea\xc2\xc8\xc3\xa9\xf7\x4d\x01\x09\x97\x97\xac\x88\xe0"
        "\x6c\xaf\x2a\x31\x15\xa3\x11\x51\xe5\xb2\xd3\xc6\x9d\x1b\x85\x0a"
        "\xa6\x7b\x3f\x51\x36\x2e\xf3\x7a\x31\xd3\x18\x9f\xa9\xc0\xcc\x71"
        "\xae\x18\x36\x49\x34\x53\x98\x34\xdb\x5d\x74\x73\xbc\xb0\x79\xeb"
        "\x18\x3d\x7a\xad\x91\x2e\x93\xee\x90\xfb\x2e\x23\x66\xd8\x8d\x04"
        "\xe2\x7b\xae\x3b\x47\x2d\x7b\x8c\xde\x0e";
    const auto params = range::detail::setup_selection(
        p.group_ctx, p.ring_ctx, p.g, p.h, 12, 3, true);
    auto proof = range::initialize_proof(params);
    const std::string encoding(bytes, sizeof(bytes) - 1);
    std::istringstream input(encoding);
    ASSERT_TRUE(input >> proof);
    ASSERT_EQ(input.peek(), std::char_traits<char>::eof());

    std::ostringstream parent;
    parent << "indices";
    const auto weights = range::detail::selection_weights(params, true, proof, parent);
    ASSERT_EQ(weights.size(), 3u);
    const auto v = p.g * scalar(9) +
        p.h * (scalar(1) + weights[1] * scalar(16) + weights[2] * scalar(4095));
    parent << "corrections";
    EXPECT_TRUE(range::detail::verify_embedded(params, true, {v, weights}, proof, parent.view()));
    std::ostringstream output;
    output << proof;
    EXPECT_EQ(output.str(), encoding);
}

TEST_F(AggregateBulletProofPlusPlusTest, ChecksAnOpeningOfOneWeightedSum) {
    const std::string memo("public\0sum", 10);
    const auto proof = range::prove(pp, statement, witness, memo);
    ASSERT_TRUE(range::verify(pp, statement, proof, memo));
    EXPECT_FALSE(range::verify(pp, statement, proof, "public"));
    // A change to a weight on a zero value leaves V unchanged.
    statement.weights[0] += scalar(1);
    EXPECT_FALSE(range::verify(pp, statement, proof, memo));
    statement.weights[0] -= scalar(1);
    std::swap(statement.weights[1], statement.weights[2]);
    EXPECT_FALSE(range::verify(pp, statement, proof, memo));
    std::swap(statement.weights[1], statement.weights[2]);
    statement.aggregate.add_inplace(p.h);
    EXPECT_FALSE(range::verify(pp, statement, proof, memo));
    EXPECT_FALSE(range::verify(pp, statement, range::prove(pp, statement, witness)));
}

TEST_F(AggregateBulletProofPlusPlusTest, RejectsInvalidWeightsInputsAndContexts) {
    const auto proof = range::prove(pp, statement, witness);
    const auto other = range::setup(kCurve, 12, 3);
    for (const auto& w : {scalar(0), other.circuit.ring_ctx->get_one()}) {
        auto changed = statement;
        changed.weights[0] = w;
        EXPECT_FALSE(range::verify(pp, changed, proof));
        EXPECT_THROW(range::prove(pp, changed, witness), std::invalid_argument);
    }
    auto changed = statement;
    changed.weights.clear();
    EXPECT_FALSE(range::verify(pp, changed, proof));
    changed = statement;
    changed.aggregate = other.circuit.g;
    EXPECT_FALSE(range::verify(pp, changed, proof));
    auto invalid = pp;
    invalid.circuit.norm.vector_h.pop_back();
    EXPECT_FALSE(range::verify(invalid, statement, proof));
    invalid = pp;
    invalid.circuit.norm.vector_g[0] = other.circuit.g;
    EXPECT_THROW(range::prove(invalid, statement, witness), std::invalid_argument);
    EXPECT_FALSE(range::verify(invalid, statement, proof));
    invalid = pp;
    ++invalid.value_count;
    EXPECT_FALSE(range::verify(invalid, statement, proof));
    witness.values[1] = scalar(4096);
    EXPECT_THROW(range::prove(pp, statement, witness), std::invalid_argument);
    EXPECT_THROW(range::prove_delayed(pp, witness.values, randomness), std::invalid_argument);
    witness.values.pop_back();
    EXPECT_THROW(range::prove(pp, statement, witness), std::invalid_argument);
    EXPECT_THROW(range::setup(kCurve, 32, 0), std::invalid_argument);
    EXPECT_THROW(range::setup(kCurve, 60, std::numeric_limits<std::size_t>::max()),
                 std::invalid_argument);
}

TEST_F(AggregateBulletProofPlusPlusTest, DelaysTheBridgeUntilBothCommitmentsAreFixed) {
    const auto proof = range::prove_delayed(pp, witness.values, randomness, "bridge");
    ASSERT_TRUE(range::verify_delayed(pp, proof, "bridge"));
    const auto w = range::delayed_weights(pp, proof, "bridge");
    ASSERT_EQ(w.size(), 3u);

    // The delayed weights start at z^2.
    // Recover z by division, then check both the initial power and the common ratio.
    const auto z = w[1] / w[0];
    EXPECT_EQ(w[0], z * z);
    EXPECT_EQ(w[2], w[1] * z);

    // Compute the sum of points independently of the prover's two scalar products.
    auto v = p.group_ctx->get_infinity();
    for (std::size_t j = 0; j < w.size(); ++j) {
        v.add_inplace((p.g * randomness[j] + p.h * witness.values[j]) * w[j]);
    }
    EXPECT_EQ(proof.aggregate, v);
    EXPECT_FALSE(range::verify(pp, {v, w}, proof.argument, "bridge"));
    EXPECT_FALSE(range::verify_delayed(pp, proof, "other"));
    for (auto field : {&range::Proof::c_l, &range::Proof::c_o}) {
        auto changed = proof;
        (changed.argument.*field).add_inplace(p.h);
        EXPECT_NE(range::delayed_weights(pp, changed, "bridge"), w);
        EXPECT_FALSE(range::verify_delayed(pp, changed, "bridge"));
    }
    auto changed = proof;
    changed.aggregate.add_inplace(p.g);
    EXPECT_EQ(range::delayed_weights(pp, changed, "bridge"), w);
    EXPECT_FALSE(range::verify_delayed(pp, changed, "bridge"));
    randomness.pop_back();
    EXPECT_THROW(range::prove_delayed(pp, witness.values, randomness), std::invalid_argument);
}

TEST_F(AggregateBulletProofPlusPlusTest, EncodesOnlyOneBridgeAndChecksEveryTruncation) {
    const auto proof = range::prove_delayed(pp, witness.values, randomness);
    std::stringstream stream;
    ASSERT_TRUE(stream << proof);
    // One aggregate, four circuit commitments and three pairs (X, R) give eleven points.
    // The final opening contains one linear and two norm coordinates.
    EXPECT_EQ(stream.view().size(), 11 * p.group_ctx->get_point_byte_len() +
                                    3 * p.ring_ctx->element_byte_len);
    auto decoded = range::initialize_delayed_proof(pp);
    ASSERT_TRUE(stream >> decoded);
    EXPECT_EQ(decoded, proof);
    EXPECT_TRUE(range::verify_delayed(pp, decoded));
    const auto bytes = stream.str();
    const auto previous = range::initialize_delayed_proof(pp);
    decoded = previous;
    for (std::size_t i = 0; i < bytes.size(); ++i) {
        std::istringstream prefix(bytes.substr(0, i));
        ASSERT_FALSE(prefix >> decoded);
        ASSERT_EQ(decoded, previous) << "prefix length " << i;
    }
    auto bad = bytes;
    bad[0] = 0;
    bad[1] = 1;
    std::istringstream noncanonical(bad);
    EXPECT_FALSE(noncanonical >> decoded);
    EXPECT_EQ(decoded, previous);
}

TEST_F(AggregateBulletProofPlusPlusTest, ChecksTheTwoValueRowsWithOneFoldingArgument) {
    const auto params = range::detail::setup_selection(p.group_ctx, p.ring_ctx, p.g, p.h,
                                                       12, 3, true);
    range::Proof proof;
    EXPECT_THROW(range::detail::prepare(params, witness.values, true, proof),
                 std::invalid_argument);
    witness.values[0] = scalar(1);
    auto state = range::detail::prepare(params, witness.values, true, proof);

    // Model the parent's transcript up to the index commitments.
    // Both rows use the powers 1, z, z^2 derived at this stage.
    std::ostringstream parent;
    parent << "indices";
    const auto weights = range::detail::selection_weights(params, true, proof, parent);
    ASSERT_EQ(weights.size(), 3u);
    EXPECT_EQ(weights.front(), scalar(1));
    EXPECT_EQ(weights[2], weights[1] * weights[1]);

    // Construct V from the unshifted row alone.
    // The verifier derives the second commitment by subtracting h*(1 + z + z^2).
    const auto v = p.g * witness.randomness +
        p.h * (scalar(1) + weights[1] * scalar(16) + weights[2] * scalar(4095));
    parent << "corrections";
    range::detail::respond(params, std::move(state), true, weights, witness.randomness,
                           proof, parent.view());
    ASSERT_TRUE(range::detail::verify_embedded(params, true, {v, weights}, proof, parent.view()));
    EXPECT_FALSE(range::detail::verify_embedded(params, false, {v, weights}, proof, parent.view()));
    EXPECT_FALSE(range::detail::verify_embedded(
        params, true, {v + p.h, weights}, proof, parent.view()));
    EXPECT_FALSE(range::detail::verify_embedded(params, true, {v, weights}, proof, "different"));
    EXPECT_FALSE(range::verify(pp, {v, weights}, proof, parent.view()));
    static_assert(!std::is_copy_constructible_v<range::detail::ProverState>);
    static_assert(std::is_move_constructible_v<range::detail::ProverState>);
    EXPECT_THROW(range::detail::respond(params, std::move(state), true, weights,
        witness.randomness, proof, parent.view()), std::invalid_argument);
    EXPECT_EQ(proof.norm.x.size(), 3u);
    EXPECT_EQ(proof.norm.n.size(), 4u);
}

TEST_F(AggregateBulletProofPlusPlusTest, SelectedTermsGiveTheSameEquationAsExplicitRows) {
    for (const bool positive : {false, true}) {
        SCOPED_TRACE(positive);
        const auto params = range::detail::setup_selection(
            p.group_ctx, p.ring_ctx, p.g, p.h, 12, 3, positive);
        witness.values[0] = scalar(positive ? 1 : 0);
        range::Proof proof;
        auto state = range::detail::prepare(params, witness.values, positive, proof);

        // Model the selection equation V = sum_j w_j*C_j - 5*g.
        std::ostringstream parent;
        std::vector<ECPoint> commitments;
        for (std::size_t j = 0; j < params.value_count; ++j) {
            commitments.push_back(p.g * randomness[j] + p.h * witness.values[j]);
            parent << commitments.back();
        }
        range::detail::FirstRound first;
        const auto w = range::detail::selection_weights(params, positive, proof, parent, &first);
        ASSERT_EQ(w.size(), params.value_count);
        const auto correction = scalar(5);
        parent << correction;
        auto gamma = -correction;
        auto v = p.g * gamma;
        auto sum = scalar(0);
        for (std::size_t j = 0; j < w.size(); ++j) {
            gamma += w[j] * randomness[j];
            v.add_inplace(commitments[j] * w[j]);
            sum += w[j];
        }
        // The index proof supplies z_g and x^m separately. Check the resulting
        // argument against the explicit opening gamma = z_g / x^m below.
        const auto divisor = scalar(343);
        const auto z_g = gamma * divisor;
        range::detail::respond_selected(params, std::move(state), positive, w, z_g,
                                        proof, parent.view(), first, &divisor);
        const std::vector<const ECPoint*> points{
            &commitments[0], &commitments[1], &commitments[2], &p.g};
        const std::vector<ZnElement> scalars{w[0], w[1], w[2], -correction};
        ASSERT_TRUE(range::detail::verify_selected(
            params, positive, points, scalars, w, proof, parent.view(), first));

        // G = x^m V has the same opening after division by x^m. For the
        // positive interval only G is divided, whereas the shift is h*sum_j w_j.
        auto scaled = scalars;
        for (auto& a : scaled) {
            a *= divisor;
        }
        EXPECT_TRUE(range::detail::verify_selected(
            params, positive, points, scaled, w, proof, parent.view(), first, &divisor));
        EXPECT_FALSE(range::detail::verify_selected(
            params, positive, points, scalars, w, proof, parent.view(), first, &divisor));

        // Check Eq. (25) independently with one explicit point per row.
        // The reciprocal challenge must still use the selection transcript.
        bpp::Statement rows{{v}};
        if (positive) {
            rows.commitments.push_back(v - p.h * sum);
        }
        std::ostringstream transcript;
        transcript.imbue(std::locale::classic());
        transcript << "taihang/aggregate-bulletproof-plus-plus/v1/P-256/selected-linear/"
                   << "12/3/" << params.circuit.max_aggregation << '/'
                   << parent.view().size() << '/' << parent.view() << p.g << p.h;
        for (const auto& weight : w) {
            transcript << weight;
        }
        EXPECT_TRUE(bpp::detail::verify_embedded(params.circuit, rows, w, proof, transcript));
        EXPECT_FALSE(range::detail::verify_embedded(
            params, positive, {v, w}, proof, parent.view(), &first));
        EXPECT_FALSE(range::detail::verify_selected(
            params, positive, points, scalars, w, proof, "other", first));
        EXPECT_FALSE(range::detail::verify_selected(
            params, !positive, points, scalars, w, proof, parent.view(), first));
    }
}

TEST_F(AggregateBulletProofPlusPlusTest, RejectsInvalidSelectionDivisors) {
    const auto other = range::setup(kCurve, 12, 3);
    for (const auto& divisor : {scalar(0), other.circuit.ring_ctx->get_one()}) {
        range::Proof proof;
        auto state = range::detail::prepare(pp, witness.values, false, proof);
        std::ostringstream parent;
        parent << p.g << p.h;
        range::detail::FirstRound first;
        const auto w = range::detail::selection_weights(pp, false, proof, parent, &first);
        ASSERT_EQ(w.size(), pp.value_count);
        EXPECT_THROW(range::detail::respond_selected(pp, std::move(state), false, w,
            witness.randomness, proof, parent.view(), first, &divisor), std::invalid_argument);
    }
}

TEST_F(AggregateBulletProofPlusPlusTest, ChecksSelectedPointsCoefficientsAndWeights) {
    range::Proof proof;
    auto state = range::detail::prepare(pp, witness.values, false, proof);
    std::ostringstream parent;
    parent << p.g << p.h;
    range::detail::FirstRound first;
    const auto w = range::detail::selection_weights(pp, false, proof, parent, &first);
    ASSERT_EQ(w.size(), pp.value_count);
    const auto value = w[1] * scalar(16) + w[2] * scalar(4095);
    const auto& gamma = witness.randomness;
    parent << gamma << value;
    range::detail::respond_selected(pp, std::move(state), false, w, gamma,
                                    proof, parent.view(), first);
    const auto check = [&](const std::vector<const ECPoint*>& points,
                           const std::vector<ZnElement>& scalars,
                           const std::vector<ZnElement>& weights) {
        return range::detail::verify_selected(pp, false, points, scalars, weights,
                                              proof, parent.view(), first);
    };
    ASSERT_TRUE(check({&p.g, &p.h}, {gamma, value}, w));
    const auto other = range::setup(kCurve, 12, 3);
    for (const auto& divisor : {scalar(0), other.circuit.ring_ctx->get_one()}) {
        EXPECT_FALSE(range::detail::verify_selected(pp, false, {&p.g, &p.h}, {gamma, value},
                                                     w, proof, parent.view(), first, &divisor));
    }

    // Even the right opening of V cannot replace the other selection equation.
    const auto reject = [&](const ZnElement& scale, auto& bases, auto& coefficients) {
        bases.push_back(&p.g);
        bases.push_back(&p.h);
        coefficients.push_back(scale * gamma);
        coefficients.push_back(scale * value);
        return false;
    };
    EXPECT_FALSE(range::detail::verify_selected(
        pp, false, {scalar(1), reject}, w, proof, parent.view(), first));
    EXPECT_FALSE(check({&p.g, &p.h}, {gamma + scalar(1), value}, w));
    EXPECT_FALSE(check({&p.h, &p.g}, {gamma, value}, w));
    EXPECT_FALSE(check({&p.g, &p.h}, {gamma, value}, {scalar(2), w[1], w[2]}));
    EXPECT_FALSE(check({&p.g, &p.h}, {gamma, value}, {w[0], w[1], scalar(0)}));
    EXPECT_FALSE(check({&p.g, &p.h}, {gamma}, w));
    EXPECT_FALSE(check({}, {}, w));
    EXPECT_FALSE(check({nullptr, &p.h}, {gamma, value}, w));
    EXPECT_FALSE(check({&other.circuit.g, &p.h}, {gamma, value}, w));
    EXPECT_FALSE(check({&p.g, &p.h}, {ZnElement(other.circuit.ring_ctx, gamma.value), value}, w));
    proof.c_l.add_inplace(p.g);
    EXPECT_FALSE(check({&p.g, &p.h}, {gamma, value}, w));
}

TEST(AggregateBulletProofPlusPlusStandaloneTest, NonPowerOfTwoCountsAndFullWidth) {
    for (std::size_t count : {1u, 2u, 5u, 17u}) {
        const auto pp = range::setup(kCurve, 64, count);
        const auto& p = pp.circuit;
        const auto one = p.ring_ctx->get_one();
        const auto high = ZnElement(p.ring_ctx, BigInt(UINT64_MAX));
        range::Statement statement{p.group_ctx->get_infinity(), {}};
        range::Witness witness{{}, p.ring_ctx->get_zero()};
        for (std::size_t i = 0; i < count; ++i) {
            const auto w = i % 2 ? -one : one;
            statement.weights.push_back(w);
            witness.values.push_back(high);
            statement.aggregate.add_inplace(p.h * (high * w));
        }
        const auto proof = range::prove(pp, statement, witness);
        std::stringstream encoded;
        auto copy = range::initialize_proof(pp);
        ASSERT_TRUE((encoded << proof) && (encoded >> copy));
        EXPECT_EQ(copy, proof);
        EXPECT_TRUE(range::verify(pp, statement, copy));
        if (count == 1) {
            EXPECT_FALSE(bpp::verify(p, {{statement.aggregate}}, copy));
        }
    }
}

TEST_F(AggregateBulletProofPlusPlusTest, ChecksTheOpeningBeforeComputingTheWeightedSum) {
    range::Proof proof;
    auto state = range::detail::prepare(pp, witness.values, false, proof);
    const auto other = range::setup(kCurve, 12, 3);
    state.values[1] = other.circuit.ring_ctx->get_one();
    EXPECT_THROW(range::detail::respond(pp, std::move(state), false, statement.weights,
                                        witness.randomness, proof, "selection"),
                 std::invalid_argument);
}

TEST_F(AggregateBulletProofPlusPlusTest, ReusesOnlyTheCurrentSelectionCommitments) {
    range::Proof proof;
    auto state = range::detail::prepare(pp, witness.values, false, proof);
    std::ostringstream parent, direct;
    range::detail::FirstRound first;
    const auto weights = range::detail::selection_weights(pp, false, proof, parent, &first);
    ASSERT_EQ(weights.size(), pp.value_count);
    ASSERT_EQ(weights, range::detail::selection_weights(pp, false, proof, direct));
    EXPECT_EQ(parent.view(), direct.view());

    auto v = p.g * witness.randomness;
    for (std::size_t j = 0; j < weights.size(); ++j) {
        v.add_inplace(p.h * (weights[j] * witness.values[j]));
    }
    range::detail::respond(pp, std::move(state), false, weights, witness.randomness,
                           proof, parent.view(), &first);
    const range::Statement selected{v, weights};
    ASSERT_TRUE(range::detail::verify_embedded(pp, false, selected, proof, parent.view()));
    ASSERT_TRUE(range::detail::verify_embedded(pp, false, selected, proof, parent.view(), &first));
    const auto other = proof;
    EXPECT_FALSE(range::detail::verify_embedded(pp, false, selected, other, parent.view(), &first));
    const auto copy = pp;
    EXPECT_FALSE(range::detail::verify_embedded(
        copy, false, selected, proof, parent.view(), &first));
    range::detail::FirstRound empty;
    EXPECT_FALSE(range::detail::verify_embedded(pp, false, selected, proof, parent.view(), &empty));
    const auto bits = pp.circuit.range_bits;
    pp.circuit.range_bits = 8;
    EXPECT_FALSE(first.matches(pp.circuit, proof));
    pp.circuit.range_bits = bits;
    const auto u = pp.circuit.norm.u;
    pp.circuit.norm.u = p.g;
    EXPECT_FALSE(range::detail::verify_embedded(pp, false, selected, proof, parent.view(), &first));
    pp.circuit.norm.u = u;
    ASSERT_TRUE(range::detail::verify_embedded(pp, false, selected, proof, parent.view(), &first));
    proof.c_o.add_inplace(p.g);
    EXPECT_FALSE(first.matches(pp.circuit, proof));
    EXPECT_FALSE(range::detail::verify_embedded(pp, false, selected, proof, parent.view(), &first));
}

TEST_F(AggregateBulletProofPlusPlusTest, ChecksCapacityBeforeDerivingWeights) {
    auto proof = range::prove_delayed(pp, witness.values, randomness);
    auto inconsistent = pp;
    inconsistent.circuit.norm.vector_g.pop_back();
    EXPECT_FALSE(range::verify_delayed(inconsistent, proof));
    EXPECT_THROW(range::delayed_weights(inconsistent, proof), std::invalid_argument);

    // The public count and the circuit capacity must agree with the generator basis.
    inconsistent = pp;
    inconsistent.value_count = inconsistent.circuit.max_aggregation = 64;
    EXPECT_FALSE(range::verify_delayed(inconsistent, proof));
    EXPECT_THROW(range::delayed_weights(inconsistent, proof), std::invalid_argument);

    auto point = std::move(proof.aggregate);
    EXPECT_FALSE(range::verify_delayed(pp, proof));
    proof.aggregate = std::move(point);
    EXPECT_TRUE(range::verify_delayed(pp, proof));
}

} // namespace
