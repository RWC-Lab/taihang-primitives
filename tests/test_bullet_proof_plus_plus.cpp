#include <gtest/gtest.h>

#include <openssl/obj_mac.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <taihang/zkp/range_proofs/bullet_proof.hpp>
#include <taihang/zkp/range_proofs/bullet_proof_plus_plus.hpp>

namespace {

using namespace taihang;
namespace bp = taihang::zkp::range_proofs::bulletproof;
namespace bpp = taihang::zkp::range_proofs::bulletproof_plus_plus;

constexpr int kCurve = NID_X9_62_prime256v1;

struct Instance {
    bpp::Statement statement;
    bpp::Witness witness;
};

Instance instance(const bpp::PublicParameters& pp, const std::vector<std::uint64_t>& values) {
    Instance result;
    for (auto value : values) {
        const auto r = pp.ring_ctx->gen_random();
        const ZnElement v(pp.ring_ctx, BigInt(value));
        result.witness.randomness.push_back(r);
        result.witness.values.push_back(v);
        result.statement.commitments.push_back(pp.g * r + pp.h * v);
    }
    return result;
}

class BulletProofPlusPlusTest : public ::testing::Test {
protected:
    bpp::PublicParameters pp = bpp::setup(kCurve, 32, 8);

    // Exercise carries into the second and third hexadecimal digits within a single proof.
    Instance input = instance(pp, {0, 15, 16, 255, 256});
};

TEST(BulletProofPlusPlusStandaloneTest, Single64BitRange) {
    const auto pp = bpp::setup(kCurve, 64, 1);
    for (auto value : std::array<std::uint64_t, 8>{
             0, 1, 15, 16, 255, 256, 0x0123456789abcdefULL, UINT64_MAX}) {
        SCOPED_TRACE(value);
        const auto [statement, witness] = instance(pp, {value});
        const auto proof = bpp::prove(pp, statement, witness, "64-bit");
        ASSERT_TRUE(bpp::verify(pp, statement, proof, "64-bit"));
        EXPECT_EQ(proof.norm.x.size(), 3u);
        EXPECT_EQ(proof.norm.r.size(), 3u);
        EXPECT_EQ(proof.norm.l.size(), 1u);
        EXPECT_EQ(proof.norm.n.size(), 2u);
        std::ostringstream encoded;
        encoded << proof;
        EXPECT_EQ(encoded.view().size(), 10 * pp.group_ctx->get_point_byte_len() +
                                         3 * pp.ring_ctx->element_byte_len);
    }
}

TEST_F(BulletProofPlusPlusTest, AcceptsFiveCommitments) {
    const auto proof = bpp::prove(pp, input.statement, input.witness);
    ASSERT_TRUE(bpp::verify(pp, input.statement, proof));
    EXPECT_EQ(proof.norm.x.size(), 4u);
    EXPECT_EQ(proof.norm.l.size(), 1u);
    EXPECT_EQ(proof.norm.n.size(), 4u);
}

TEST(BulletProofPlusPlusStandaloneTest, IndependentP256Vector) {
    // Independent affine P-256 calculation for v = 0x0123456789abcdef, r = 7.
    // Interpolate T^2 f(T) at 1,...,9 to obtain the error rows,
    // then interpolate each folding commitment at gamma = 0,1.
    const auto pp = bpp::setup(kCurve, 64, 1);
    const ZnElement v(pp.ring_ctx, BigInt(0x0123456789abcdefULL));
    const ZnElement r(pp.ring_ctx, BigInt(7));
    const bpp::Statement statement{{pp.g * r + pp.h * v}};
    constexpr char bytes[] =
        "\x02\xeb\x21\x8d\x68\x57\x33\x23\xa9\x0a\xfd\x9d\x99\xc5\x83\x17"
        "\x05\x29\x09\x5c\xc3\x1a\x28\x32\xeb\x47\x24\x6c\xbf\x14\x7d\x71"
        "\x96\x03\xb2\x0e\x0b\xea\x73\x7e\x2a\x66\x4b\xd7\x49\xfc\xb8\xeb"
        "\x44\x42\xda\xbf\x82\x52\x4c\xc4\x82\x04\xb8\x55\x75\x84\xb0\x3e"
        "\x2f\x66\x03\x7a\xea\xd5\x87\xae\x16\x9d\xac\x6b\xab\xa1\x32\x80"
        "\x53\xfe\x14\xf0\xd2\x55\xc1\x80\xb1\x3f\xcb\xef\xf5\x08\xd3\x62"
        "\x48\x06\x64\x03\x72\x95\xcf\xf1\x2a\xb6\x90\x07\x30\xc9\xdd\xf5"
        "\xb9\x0f\xac\x34\xc2\x73\xc0\xd8\x90\xfa\x1b\x8a\x11\xf4\x4e\xb6"
        "\xbb\x9f\x2b\x10\x03\x1b\x9a\xef\x1a\xdc\x5d\xec\x06\xf5\x14\x63"
        "\x09\xb5\xee\xbf\x31\xef\x30\xe8\xc4\xc9\x71\xb6\x7f\x7b\xe1\x6c"
        "\x16\x5b\x5b\x68\xcb\x02\x1b\x09\x90\x25\xdd\xdd\xe0\xec\x48\xed"
        "\x5b\xb7\xcf\xe9\x76\x21\xa2\xbb\xc0\x53\xf0\xbd\x3b\x30\x51\x84"
        "\x4e\x9b\xf7\xcc\xa0\xa3\x02\x2d\x29\x79\x42\xb7\x05\xc2\xaf\x14"
        "\x5e\xf4\x56\x4e\x50\xef\x6c\xa5\xa2\x12\x90\x2f\xe4\xb2\xad\x95"
        "\x41\xf9\x60\xc2\xc0\x60\x82\x03\x7f\x36\x47\x7c\x90\x82\xd7\xc1"
        "\x15\xb3\x85\x34\x74\x9b\x90\x56\xa8\x79\xe8\x6a\x56\xf8\x8d\x86"
        "\xb3\x5a\x84\xea\xee\x62\xc6\x9d\x02\x6b\xbb\x03\xb1\x24\xc3\x22"
        "\x06\x7f\x30\x0e\xc4\xf9\x8b\x6b\x9f\xde\xd3\x60\xd1\x19\xe7\x48"
        "\xe9\x23\x7c\xdc\x8f\x62\x8e\x7e\x8f\x03\xce\x9e\xf9\x27\x27\x0d"
        "\x10\x42\xa7\x44\x12\x9b\xd0\xfa\x0d\x38\x81\xb6\xab\xb6\xe9\x63"
        "\x4e\xa9\xdb\x8c\xe5\xdc\xd8\xf8\x98\x0b\x47\x21\x44\x80\xb2\xf8"
        "\x6d\xe6\xfe\x57\x1b\x4b\xac\x45\xae\x52\x2c\xbe\x2d\x2b\x73\x4d"
        "\x4b\xc9\x15\x4e\xe3\x6f\x68\x0e\x57\x72\x15\x78\x24\x96\x71\x1f"
        "\x4f\xbc\xac\xad\x22\x07\x5a\x9e\x63\x12\xb4\x61\x88\xe1\xdc\xc4"
        "\x76\x75\x06\x7d\x16\x05\xc6\xd0\x9a\x6d\x65\x95\x1f\x9f\x1b\xb9"
        "\xb2\x29\x97\xcc\xc1\x54\x10\x23\x2b\xb2\x70\xf5\x42\x9f\xd5\x85"
        "\x66\x75\x79\x04\x0d\x17\xaa\xb7\xaa\xea";
    const std::string encoding(bytes, sizeof(bytes) - 1);
    auto proof = bpp::initialize_proof(pp, 1);
    std::istringstream input(encoding);
    ASSERT_TRUE(input >> proof);
    ASSERT_TRUE(bpp::verify(pp, statement, proof, "taihang-reference"));
    EXPECT_FALSE(bpp::verify(pp, statement, proof, "taihang-reference-2"));
    std::ostringstream output;
    output << proof;
    EXPECT_EQ(encoding, output.str());
}

TEST(BulletProofPlusPlusStandaloneTest, AggregatesPaddedAndFullDigitBlocks) {
    for (std::size_t bits : {8u, 16u, 32u, 64u}) {
        const auto pp = bpp::setup(kCurve, bits, 64);
        for (std::size_t m : {1u, 2u, 3u, 4u, 5u, 7u, 8u, 16u, 32u, 64u}) {
            SCOPED_TRACE(::testing::Message() << bits << " bits, " << m << " values");
            const auto maximum = UINT64_MAX >> (64 - bits);
            std::vector<std::uint64_t> values(m, maximum);
            for (std::size_t i = 1; i < m; ++i) {
                values[i] = i % 2 == 0 ? 0 : i;
            }
            const auto [statement, witness] = instance(pp, values);
            const auto proof = bpp::prove(pp, statement, witness, "batch");
            ASSERT_TRUE(bpp::verify(pp, statement, proof, "batch"));

            // Derive the encoded size from the number of four-bit digits.
            // The multiplicities alone need fifteen coordinates,
            // hence a minimum padded length of sixteen.
            const auto n = std::bit_ceil(std::max<std::size_t>(16, m * bits / 4));
            const auto rounds = std::max<std::size_t>(3, static_cast<std::size_t>(
                std::bit_width(n)) - 3);

            // The four circuit points precede one pair per fold.
            // The eight linear coordinates have reduced to one by the third fold.
            const auto points = 4 + 2 * rounds;
            const auto scalars = 1 + (n >> rounds);
            std::stringstream bytes;
            bytes << proof;
            ASSERT_EQ(bytes.view().size(), points * pp.group_ctx->get_point_byte_len() +
                                           scalars * pp.ring_ctx->element_byte_len);
            auto decoded = bpp::initialize_proof(pp, m);
            ASSERT_TRUE(bytes >> decoded);
            EXPECT_EQ(decoded, proof);
            EXPECT_TRUE(bpp::verify(pp, statement, decoded, "batch"));
        }
    }
}

TEST(BulletProofPlusPlusStandaloneTest, ProvesEveryFourBitDigit) {
    const auto pp = bpp::setup(kCurve, 4, 1);
    for (std::uint64_t digit = 0; digit < 16; ++digit) {
        const auto [statement, witness] = instance(pp, {digit});
        EXPECT_TRUE(bpp::verify(pp, statement, bpp::prove(pp, statement, witness)));
    }
}

TEST(BulletProofPlusPlusStandaloneTest, AcceptsZeroValueAndZeroBlinding) {
    const auto pp = bpp::setup(kCurve, 32, 1);
    const bpp::Statement statement{{pp.group_ctx->get_infinity()}};
    const bpp::Witness witness{{pp.ring_ctx->get_zero()}, {pp.ring_ctx->get_zero()}};
    const auto proof = bpp::prove(pp, statement, witness);
    EXPECT_TRUE(bpp::verify(pp, statement, proof));
    EXPECT_NE(proof, bpp::prove(pp, statement, witness));
}

TEST(BulletProofPlusPlusStandaloneTest, UsesTheExistingPedersenCommitments) {
    const auto old = bp::setup(kCurve, 32, 4);
    const auto pp = bpp::setup(old.group_ctx, old.ring_ctx, old.g, old.h, 32, 4);
    const auto [statement, witness] = instance(pp, {0, 16, 256, UINT32_MAX});
    const bp::Statement commitments{statement.commitments};
    const bp::Witness opening{witness.randomness, witness.values};
    EXPECT_TRUE(bp::verify(old, commitments, bp::prove(old, commitments, opening)));
    const auto proof = bpp::prove(pp, statement, witness);
    EXPECT_TRUE(bpp::verify(pp, statement, proof));
    const auto larger = bpp::setup(old.group_ctx, old.ring_ctx, old.g, old.h, 32, 16);
    EXPECT_TRUE(bpp::verify(larger, statement, proof));

    // Use independent nonstandard Pedersen bases from the same group.
    const auto custom = bpp::setup(old.group_ctx, old.ring_ctx, old.u, old.h, 32, 4);
    const auto other = instance(custom, {1, 2, 3});
    const auto own = bpp::prove(custom, other.statement, other.witness);
    EXPECT_TRUE(bpp::verify(custom, other.statement, own));
    EXPECT_FALSE(bpp::verify(pp, other.statement, own));
}

TEST(BulletProofPlusPlusStandaloneTest, RejectsTheExclusiveUpperBound) {
    for (std::size_t bits : {4u, 8u, 12u, 16u, 28u, 32u, 60u, 64u}) {
        const auto pp = bpp::setup(kCurve, bits, 3);
        auto [statement, witness] = instance(pp, {0, 1, 2});
        const auto bound = kBigIntOne.lshift(static_cast<int>(bits));
        const auto proof = bpp::prove(pp, statement, witness);
        witness.values[1] = ZnElement(pp.ring_ctx, bound);
        EXPECT_THROW(bpp::prove(pp, statement, witness), std::invalid_argument);
        statement.commitments[1] = pp.g * witness.randomness[1] + pp.h * witness.values[1];
        EXPECT_FALSE(bpp::verify(pp, statement, proof));
        witness.values[1] = -pp.ring_ctx->get_one();
        EXPECT_THROW(bpp::prove(pp, statement, witness), std::invalid_argument);
        statement.commitments[1] = pp.g * witness.randomness[1] - pp.h;
        EXPECT_FALSE(bpp::verify(pp, statement, proof));
    }
}

TEST(BulletProofPlusPlusStandaloneTest, SupportsAllDigitWidths) {
    for (std::size_t bits = 4; bits <= 64; bits += 4) {
        SCOPED_TRACE(bits);
        const auto pp = bpp::setup(kCurve, bits, 3);
        const auto [statement, witness] = instance(pp, {0, 1, UINT64_MAX >> (64 - bits)});
        const auto proof = bpp::prove(pp, statement, witness);
        ASSERT_TRUE(bpp::verify(pp, statement, proof));
    }
}

TEST_F(BulletProofPlusPlusTest, VerifiesWithIndependentlyDerivedParameters) {
    const auto proof = bpp::prove(pp, input.statement, input.witness, "payment");
    std::stringstream wire;
    for (const auto& v : input.statement.commitments) {
        wire << v;
    }
    wire << proof;

    // The receiver has its own group and scalar ring.
    // Only the active portion of the generator basis must agree with that of the sender.
    const auto count = input.statement.commitments.size();
    const auto receiver = bpp::setup(kCurve, 32, count);
    bpp::Statement statement;
    statement.commitments.resize(count, ECPoint(receiver.group_ctx));
    for (auto& point : statement.commitments) {
        ASSERT_TRUE(wire >> point);
    }
    auto decoded = bpp::initialize_proof(receiver, count);
    ASSERT_TRUE(wire >> decoded);
    EXPECT_EQ(wire.peek(), std::char_traits<char>::eof());
    EXPECT_TRUE(bpp::verify(receiver, statement, decoded, "payment"));
}

TEST_F(BulletProofPlusPlusTest, ChecksHighBitsBeforeDigitDecomposition) {
    const auto bound = kBigIntOne.lshift(32);
    // The low 32 bits still match the commitment to 16.
    input.witness.values[2] += ZnElement(pp.ring_ctx, bound);
    EXPECT_THROW(bpp::prove(pp, input.statement, input.witness), std::invalid_argument);
}

TEST_F(BulletProofPlusPlusTest, RejectsWrongValueAndBlinding) {
    auto wrong = input.witness;
    wrong.values.back() += pp.ring_ctx->get_one();
    EXPECT_FALSE(bpp::verify(pp, input.statement, bpp::prove(pp, input.statement, wrong)));
    wrong = input.witness;
    wrong.randomness.front() += pp.ring_ctx->get_one();
    EXPECT_FALSE(bpp::verify(pp, input.statement, bpp::prove(pp, input.statement, wrong)));
}

TEST_F(BulletProofPlusPlusTest, BindsOrderCountWidthAndBinaryContext) {
    const std::string context("memo\0one", 8);
    const auto proof = bpp::prove(pp, input.statement, input.witness, context);
    EXPECT_TRUE(bpp::verify(pp, input.statement, proof, context));
    EXPECT_FALSE(bpp::verify(pp, input.statement, proof, "memo"));
    auto changed = input.statement;
    std::swap(changed.commitments[0], changed.commitments[1]);
    EXPECT_FALSE(bpp::verify(pp, changed, proof, context));
    changed = input.statement;
    changed.commitments.push_back(pp.group_ctx->get_infinity());
    EXPECT_FALSE(bpp::verify(pp, changed, proof, context));

    // A single 32-bit and a single 64-bit range proof have identical lengths,
    // even though they prove different statements.
    const auto wider = bpp::setup(pp.group_ctx, pp.ring_ctx, pp.g, pp.h, 64, 1);
    const auto one = instance(pp, {15});
    const auto short_proof = bpp::prove(pp, one.statement, one.witness);
    EXPECT_FALSE(bpp::verify(wider, one.statement, short_proof));
    const auto long_proof = bpp::prove(wider, one.statement, one.witness);
    EXPECT_FALSE(bpp::verify(pp, one.statement, long_proof));
}

TEST_F(BulletProofPlusPlusTest, RejectsChangesToEachCommitment) {
    const auto proof = bpp::prove(pp, input.statement, input.witness);
    for (auto member : {&bpp::Proof::c_l, &bpp::Proof::c_o, &bpp::Proof::c_r, &bpp::Proof::c_s}) {
        auto changed = proof;
        (changed.*member).add_inplace(pp.h);
        EXPECT_FALSE(bpp::verify(pp, input.statement, changed));
    }
    for (std::size_t i = 0; i < input.statement.commitments.size(); ++i) {
        auto changed = input.statement;
        changed.commitments[i].add_inplace(pp.h);
        EXPECT_FALSE(bpp::verify(pp, changed, proof));
    }
    auto changed = proof;
    changed.norm.r.pop_back();
    EXPECT_FALSE(bpp::verify(pp, input.statement, changed));
    changed = proof;
    changed.norm.n.back() += pp.ring_ctx->get_one();
    EXPECT_FALSE(bpp::verify(pp, input.statement, changed));
    changed.norm.n.back().value = pp.ring_ctx->modulus;
    EXPECT_FALSE(bpp::verify(pp, input.statement, changed));
}

TEST_F(BulletProofPlusPlusTest, ChecksParametersBeforeAllocation) {
    EXPECT_THROW(bpp::setup(kCurve, 32, 0), std::invalid_argument);
    EXPECT_THROW(bpp::setup(kCurve, 64, std::numeric_limits<std::size_t>::max()),
                 std::invalid_argument);
    EXPECT_THROW(bpp::setup(NID_secp256k1, 32, 1), std::invalid_argument);
    for (auto bits : {0u, 1u, 7u, 65u, 128u, 256u}) {
        EXPECT_THROW(bpp::setup(kCurve, bits, 1), std::invalid_argument);
    }
    EXPECT_THROW(bpp::setup(pp.group_ctx, pp.ring_ctx, pp.g, pp.g, 32, 1),
                 std::invalid_argument);
    EXPECT_THROW(bpp::setup(pp.group_ctx, pp.ring_ctx, pp.g, -pp.g, 32, 1),
                 std::invalid_argument);
    EXPECT_THROW(bpp::setup(pp.group_ctx, pp.ring_ctx, pp.g, pp.group_ctx->get_infinity(), 32, 1),
                 std::invalid_argument);
    EXPECT_THROW(bpp::setup(pp.group_ctx, pp.ring_ctx, pp.g, pp.norm.vector_g[0], 32, 1),
                 std::invalid_argument);
    EXPECT_THROW(bpp::setup(pp.group_ctx, pp.ring_ctx, -pp.norm.vector_h[1], pp.h, 32, 1),
                 std::invalid_argument);
    EXPECT_THROW(bpp::initialize_proof(pp, 0), std::invalid_argument);
    EXPECT_THROW(bpp::initialize_proof(pp, pp.max_aggregation + 1), std::invalid_argument);
}

TEST_F(BulletProofPlusPlusTest, RejectsIncompatibleInputs) {
    const auto proof = bpp::prove(pp, input.statement, input.witness);
    const auto other = bpp::setup(kCurve, 32, 8);
    auto changed = proof;
    changed.c_o = other.h;
    EXPECT_FALSE(bpp::verify(pp, input.statement, changed));
    changed = proof;
    changed.norm.x[0] = other.g;
    EXPECT_FALSE(bpp::verify(pp, input.statement, changed));
    auto invalid = pp;
    invalid.norm.vector_g[0] = other.g;
    EXPECT_FALSE(bpp::verify(invalid, input.statement, proof));
    EXPECT_THROW(bpp::prove(invalid, input.statement, input.witness), std::invalid_argument);
    EXPECT_FALSE(bpp::verify(pp, {}, proof));
    auto oversized = input.statement;
    oversized.commitments.resize(9, pp.g);
    EXPECT_FALSE(bpp::verify(pp, oversized, proof));
    input.witness.values.pop_back();
    EXPECT_THROW(bpp::prove(pp, input.statement, input.witness), std::invalid_argument);
    input.witness.values.push_back(other.ring_ctx->get_one());
    EXPECT_THROW(bpp::prove(pp, input.statement, input.witness), std::invalid_argument);
    input.statement.commitments[0] = other.g;
    EXPECT_FALSE(bpp::verify(pp, input.statement, proof));
}

TEST_F(BulletProofPlusPlusTest, ChecksEveryTruncationAndNoncanonicalEncoding) {
    const auto proof = bpp::prove(pp, input.statement, input.witness);
    std::ostringstream out;
    out << proof;
    const auto bytes = out.str();
    auto decoded = bpp::initialize_proof(pp, input.witness.values.size());
    const auto previous = decoded;

    // A prefix that ends inside the norm proof
    // must leave the four circuit commitments unchanged as well.
    for (std::size_t length = 0; length < bytes.size(); ++length) {
        std::istringstream truncated(bytes.substr(0, length));
        ASSERT_FALSE(truncated >> decoded);
        ASSERT_EQ(decoded, previous) << "prefix length " << length;
    }

    // The fixed-width encoding of the identity has only zero bytes.
    // A zero prefix with a nonzero second byte is invalid.
    auto changed = bytes;
    changed[0] = 0;
    changed[1] = 1;
    std::istringstream infinity(changed);
    EXPECT_FALSE(infinity >> decoded);
    changed[0] = 5;
    std::istringstream invalid(changed);
    EXPECT_FALSE(invalid >> decoded);
    changed = bytes;
    const auto size = pp.ring_ctx->element_byte_len;
    changed.replace(changed.size() - size, size, size, '\xff');
    std::istringstream scalar(changed);
    EXPECT_FALSE(scalar >> decoded);
    EXPECT_EQ(decoded, previous);
    std::istringstream stream(bytes + "next");
    ASSERT_TRUE(stream >> decoded);
    EXPECT_EQ(stream.peek(), 'n');
    EXPECT_EQ(proof, decoded);
}

TEST_F(BulletProofPlusPlusTest, FirstRoundMatchesTheFullCommitmentEquation) {
    bpp::Proof proof;
    const auto state = bpp::detail::prepare(pp, input.witness.values, proof);

    // Include every coordinate of Eq. (22), even the zeros in the blinding
    // vectors and the unused coordinates of the padded norm vector.
    const auto commitment = [&](const bpp::detail::Opening& opening) {
        auto point = pp.h * opening.r[0];
        for (std::size_t j = 1; j < opening.r.size(); ++j) {
            point.add_inplace(pp.norm.vector_h[j - 1] * opening.r[j]);
        }
        return point + ec_point_msm(pp.norm.vector_g, opening.n);
    };
    for (const auto i : {3U, 6U, 7U}) {
        EXPECT_TRUE(state.left.r[i].value.is_zero());
    }
    for (const auto i : {4U, 7U}) {
        EXPECT_TRUE(state.output.r[i].value.is_zero());
    }
    EXPECT_EQ(proof.c_l, commitment(state.left));
    EXPECT_EQ(proof.c_o, commitment(state.output));
}

TEST_F(BulletProofPlusPlusTest, ChecksTheOpeningBeforeConsumingTheProverState) {
    bpp::Proof proof;
    auto state = bpp::detail::prepare(pp, input.witness.values, proof);

    // Change one input at a time.
    // A rejected call must leave the openings available for the next check
    // before the successful response consumes them.
    auto wrong = input.witness;
    const auto other = bpp::setup(kCurve, 32, 8);
    wrong.values[0] = other.ring_ctx->get_zero();
    std::ostringstream transcript;
    EXPECT_THROW(bpp::detail::respond(pp, input.statement, wrong, {}, std::move(state),
                                     proof, transcript), std::invalid_argument);
    const auto saved = state.output.r.back();
    state.output.r.back() = other.ring_ctx->get_one();
    EXPECT_THROW(bpp::detail::respond(pp, input.statement, input.witness, {}, std::move(state),
                                     proof, transcript), std::invalid_argument);
    state.output.r.back() = saved;
    const auto digit = state.digits.back();
    state.digits.back() = 16;
    EXPECT_THROW(bpp::detail::respond(pp, input.statement, input.witness, {}, std::move(state),
                                     proof, transcript), std::invalid_argument);
    state.digits.back() = digit;
    EXPECT_TRUE(transcript.view().empty());
    bpp::detail::respond(pp, input.statement, input.witness, {}, std::move(state),
                         proof, transcript);
    std::ostringstream verifier;
    EXPECT_TRUE(bpp::detail::verify_embedded(pp, input.statement, {}, proof, verifier));
    EXPECT_THROW(bpp::detail::respond(pp, input.statement, input.witness, {}, std::move(state),
                                     proof, transcript), std::invalid_argument);
}

} // namespace
