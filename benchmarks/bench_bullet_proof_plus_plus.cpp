/****************************************************************************
 * @file      bench_bullet_proof_plus_plus.cpp
 * @brief     Benchmark suite for Bulletproofs and Bulletproofs++ on P-256.
 *
 * The two protocols use the same Pedersen commitments.
 * Parameter setup, input generation and serialization
 * are outside the proving and verification times.
 * Run one protocol per process to compare peak resident memory.
 *****************************************************************************/

#include <omp.h>
#include <openssl/obj_mac.h>

#include <array>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string_view>
#include <system_error>
#include <vector>

#if defined(__linux__) || defined(__APPLE__)
#include <sys/resource.h>
#endif

#include <taihang/common/config.hpp>
#include <taihang/zkp/range_proofs/bullet_proof.hpp>
#include <taihang/zkp/range_proofs/bullet_proof_plus_plus.hpp>

namespace {

using namespace taihang;
namespace bp = zkp::range_proofs::bulletproof;
namespace bpp = zkp::range_proofs::bulletproof_plus_plus;

using Clock = std::chrono::steady_clock;
using Milliseconds = std::chrono::duration<double, std::milli>;

constexpr int kCurveId = NID_X9_62_prime256v1;
constexpr std::size_t kDefaultIterations = 10;
constexpr std::size_t kDefaultWarmups = 1;
constexpr std::size_t kRangeBits = 32;
constexpr std::string_view kContext = "bulletproof-benchmark";
constexpr std::array<std::size_t, 3> kAggregations = {1, 2, 4};
constexpr std::array<int, 4> kThreadCounts = {1, 2, 4, 8};

struct Workload {
    std::size_t iterations;
    std::size_t warmups;
    std::size_t bits;
    std::size_t count;
    int threads;
};

std::size_t number(std::string_view input) {
    std::size_t result = 0;
    const auto end = input.data() + input.size();
    const auto parsed = std::from_chars(input.data(), end, result);
    if (parsed.ec != std::errc{} || parsed.ptr != end) {
        throw std::invalid_argument("expected a nonnegative integer");
    }
    return result;
}

template <typename Function>
double average_ms(const Workload& workload, Function operation) {
    for (std::size_t i = 0; i < workload.warmups; ++i) {
        operation();
    }
    const auto start = Clock::now();
    for (std::size_t i = 0; i < workload.iterations; ++i) {
        operation();
    }
    return Milliseconds(Clock::now() - start).count() / static_cast<double>(workload.iterations);
}

// Report the peak resident set size of the process in KiB.
// In a joint run the second measurement also includes the first run's peak.
long peak_rss_kib() {
#if defined(__linux__) || defined(__APPLE__)
    struct rusage usage{};
    if (getrusage(RUSAGE_SELF, &usage) == 0) {
#ifdef __APPLE__
        return usage.ru_maxrss / 1024;
#else
        return usage.ru_maxrss;
#endif
    }
#endif
    return -1;
}

struct Elements {
    std::size_t points;
    std::size_t scalars;
};

// Bulletproofs sends A, S, T1, T2, three scalar responses and an inner-product proof
// with one final scalar per vector.
Elements count_elements(const bp::Proof& proof) {
    return {4 + proof.inner_product.left.size() + proof.inner_product.right.size(), 5};
}

// Bulletproofs++ sends four circuit commitments,
// one pair per norm round and all remaining coordinates of the two folded vectors.
Elements count_elements(const bpp::Proof& proof) {
    return {4 + proof.norm.x.size() + proof.norm.r.size(),
            proof.norm.l.size() + proof.norm.n.size()};
}

template <typename Proof, typename Parameters, typename Statement, typename Witness>
void measure(const Workload& w, std::string_view name, const Parameters& pp,
             const Statement& statement, const Witness& witness, double setup_ms) {
    Proof proof;
    const auto prove_ms = average_ms(w, [&] {
        proof = prove(pp, statement, witness, kContext);
    });
    const auto verify_ms = average_ms(w, [&] {
        if (!verify(pp, statement, proof, kContext)) {
            throw std::runtime_error("range proof verification failed");
        }
    });

    // The payload counts group and field elements only.
    // The ordinary inner-product encoding also writes its round count as an eight-byte integer.
    std::stringstream output;
    output << proof;
    const auto [points, scalars] = count_elements(proof);
    const auto payload = points * pp.group_ctx->get_point_byte_len() +
                         scalars * pp.ring_ctx->element_byte_len;
    const auto bytes = output.view().size();
    if (!output || bytes != payload + (name == "BP" ? sizeof(std::uint64_t) : 0)) {
        throw std::runtime_error("unexpected proof size");
    }
    // Both stream operators use the contexts and dimensions of the supplied proof.
    auto decoded = proof;
    if (!(output >> decoded) || output.peek() != std::char_traits<char>::eof() ||
        decoded != proof || !verify(pp, statement, decoded, kContext)) {
        throw std::runtime_error("range proof round trip failed");
    }
    std::cout << name << ',' << w.bits << ',' << w.count << ',' << w.threads << ','
              << w.iterations << ',' << w.warmups << ',' << setup_ms << ','
              << prove_ms << ',' << verify_ms << ',' << points << ',' << scalars << ','
              << payload << ',' << bytes << ',' << peak_rss_kib() << ",PASS\n";
}

struct Opening {
    BigInt randomness;
    BigInt value;
};

template <typename Statement, typename Witness, typename Parameters>
void make_workload(const Parameters& pp, const std::vector<Opening>& openings,
                   Statement& statement, Witness& witness) {
    statement.commitments.reserve(openings.size());
    witness.randomness.reserve(openings.size());
    witness.values.reserve(openings.size());
    for (const auto& opening : openings) {
        witness.randomness.emplace_back(pp.ring_ctx, opening.randomness);
        witness.values.emplace_back(pp.ring_ctx, opening.value);
        statement.commitments.push_back(pp.g * witness.randomness.back() +
                                        pp.h * witness.values.back());
    }
}

void run(const Workload& w, std::string_view protocol) {
    config::thread_num = w.threads;
    omp_set_dynamic(0);
    omp_set_num_threads(w.threads);
    // Initialize the curve and random source before timing either setup.
    const auto& group = ECGroup::get_default_group();
    const auto bound = kBigIntOne.lshift(static_cast<int>(w.bits));
    std::vector<Opening> openings;
    openings.reserve(w.count);
    for (std::size_t i = 0; i < w.count; ++i) {
        openings.push_back({gen_random_bigint_less_than(group.order),
                            gen_random_bigint_less_than(bound)});
    }

    // Use the same integer openings in the two scalar rings.
    // Compare the encoded commitments to check that both proofs refer to the same public inputs.
    std::ostringstream commitments;
    if (protocol != "BP++") {
        const auto start = Clock::now();
        const auto pp = bp::setup(kCurveId, w.bits, w.count);
        const auto setup_ms = Milliseconds(Clock::now() - start).count();
        bp::Statement statement;
        bp::Witness witness;
        make_workload(pp, openings, statement, witness);
        for (const auto& point : statement.commitments) {
            commitments << point;
        }
        measure<bp::Proof>(w, "BP", pp, statement, witness, setup_ms);
    }
    if (protocol != "BP") {
        const auto start = Clock::now();
        const auto pp = bpp::setup(kCurveId, w.bits, w.count);
        const auto setup_ms = Milliseconds(Clock::now() - start).count();
        bpp::Statement statement;
        bpp::Witness witness;
        make_workload(pp, openings, statement, witness);
        if (protocol == "both") {
            std::ostringstream encoded;
            for (const auto& point : statement.commitments) {
                encoded << point;
            }
            if (encoded.view() != commitments.view()) {
                throw std::runtime_error("Pedersen commitments differ");
            }
        }
        measure<bpp::Proof>(w, "BP++", pp, statement, witness, setup_ms);
    }
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc > 7) {
            throw std::invalid_argument("too many arguments");
        }
        const auto iterations = argc > 1 ? number(argv[1]) : kDefaultIterations;
        const auto warmups = argc > 2 ? number(argv[2]) : kDefaultWarmups;
        const auto bits = argc > 3 ? number(argv[3]) : kRangeBits;
        const auto count = argc > 4 ? number(argv[4]) : 0;
        const auto threads = argc > 5 ? number(argv[5]) : 0;
        const std::string_view protocol = argc > 6 ? argv[6] : "both";
        if (!iterations || !bits || bits > 64 || bits % 4 ||
            (argc > 4 && !count) || count > 1024 || (argc > 5 && !threads) || threads > 256 ||
            (protocol != "BP" && protocol != "BP++" && protocol != "both")) {
            throw std::invalid_argument("invalid benchmark parameters");
        }
        if (protocol != "BP++" && (!std::has_single_bit(bits) ||
                                   (count && !std::has_single_bit(count)))) {
            throw std::invalid_argument("BP requires a power-of-two width and count");
        }
        std::cout << std::fixed << std::setprecision(4)
                  << "protocol,bits,count,threads,iterations,warmups,setup_ms,prove_ms,verify_ms,"
                     "points,scalars,payload_bytes,proof_bytes,process_peak_kib,result\n";
        for (auto m : kAggregations) {
            for (int t : kThreadCounts) {
                run({iterations, warmups, bits, count ? count : m,
                     threads ? static_cast<int>(threads) : t}, protocol);
                if (threads) {
                    break;
                }
            }
            if (count) {
                break;
            }
        }
        return EXIT_SUCCESS;
    } catch (const std::exception& e) {
        std::cerr << e.what() << "\nUsage: " << argv[0]
                  << " [iterations] [warmups] [bits] [count] [threads] [both|BP|BP++]\n";
        return EXIT_FAILURE;
    }
}
