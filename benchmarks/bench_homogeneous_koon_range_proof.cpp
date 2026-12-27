/****************************************************************************
 * @file      bench_homogeneous_koon_range_proof.cpp
 * @brief     Benchmark suite for homogeneous k-out-of-n range proofs.
 *
 * Each of the k committed values lies in [0, 2^32).
 * Setup, witness generation, and statement construction
 * are outside the timed region. With --paired, compare Table 3 costs
 * on the same commitments using one thread and median running times.
 *****************************************************************************/

#include <omp.h>
#include <openssl/obj_mac.h>

#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

#include <taihang/common/config.hpp>
#include <taihang/system/cpu.hpp>
#include <taihang/zkp/range_proofs/bullet_proof.hpp>
#include <taihang/zkp/range_proofs/bullet_proof_plus_plus.hpp>
#include <taihang/zkp/k_out_of_n_protocols/homogeneous_koon_range_proof.hpp>

namespace {

using namespace taihang;
namespace protocol = zkp::koon::homogeneous_range;

using Clock = std::chrono::steady_clock;
using Milliseconds = std::chrono::duration<double, std::milli>;

constexpr int kCurveId = NID_X9_62_prime256v1;
constexpr std::size_t kRangeBits = 32;
constexpr std::string_view kContext = "koon-benchmark";
constexpr std::array<std::size_t, 3> kStatementCounts = {32, 64, 128};
constexpr std::array<std::size_t, 3> kThresholds = {1, 4, 8};
constexpr std::array<int, 4> kThreadCounts = {1, 2, 4, 8};

struct Workload {
    protocol::Witness witness;
    protocol::Statement statement;
};

struct Result {
    double prove_ms;
    double verify_ms;
    std::size_t proof_bytes;
};

std::size_t parse_count(std::string_view value, bool allow_zero) {
    std::size_t count = 0;
    const auto end = value.data() + value.size();
    const auto parsed = std::from_chars(value.data(), end, count);
    if (parsed.ec != std::errc{} || parsed.ptr != end || (!allow_zero && count == 0)) {
        throw std::invalid_argument(allow_zero ? "warmups must be a nonnegative integer"
                                               : "iterations must be a positive integer");
    }
    return count;
}

void set_threads(int count) {
    config::thread_num = count;
    omp_set_dynamic(0);
    omp_set_num_threads(count);
}

// Construct n public commitments but decompose only the k selected values.
// Generating these inputs is outside both timed regions.
Workload make_workload(const protocol::PublicParameters& pp) {
    const std::size_t n = pp.subset.statement_count;
    const std::size_t k = pp.subset.threshold;
    const auto& ring = pp.subset.ring_ctx;
    protocol::Witness witness;
    protocol::Statement statement{pp.subset.vector_g};

    // The last k commitments have known openings.
    // The range proof uses these values in reverse index order.
    const BigInt bound(std::uint64_t{1} << kRangeBits);
    for (std::size_t i = 0; i < k; ++i) {
        const std::size_t index = n - 1 - i;
        witness.indices.push_back(index);
        witness.values.emplace_back(ring, gen_random_bigint_less_than(bound));
        witness.randomness.push_back(ring->gen_random());
        statement.commitments[index] = pp.subset.g * witness.randomness.back() +
                                       pp.subset.h * witness.values.back();
    }
    return {std::move(witness), std::move(statement)};
}

// Verify each generated proof outside the timed region.
// The verification benchmark uses the last proof on the same public statement.
Result measure(const protocol::PublicParameters& pp,
               const Workload& inputs,
               std::size_t iterations,
               std::size_t warmups) {
    auto proof = protocol::initialize_proof(pp);
    auto check = [&] {
        if (!protocol::verify(pp, inputs.statement, proof, kContext)) {
            throw std::runtime_error("proof verification failed");
        }
    };
    auto generate = [&] {
        proof = protocol::prove(pp, inputs.statement, inputs.witness, kContext);
    };
    for (std::size_t i = 0; i < warmups; ++i) {
        generate();
        check();
    }
    double prove_ms = 0;
    for (std::size_t i = 0; i < iterations; ++i) {
        const auto start = Clock::now();
        generate();
        prove_ms += Milliseconds(Clock::now() - start).count();
        check();
    }
    for (std::size_t i = 0; i < warmups; ++i) {
        check();
    }
    const auto start = Clock::now();
    for (std::size_t i = 0; i < iterations; ++i) {
        check();
    }
    const double verify_ms = Milliseconds(Clock::now() - start).count();

    // Include the length fields in the serialized proof size.
    auto decoded = protocol::initialize_proof(pp);
    std::stringstream stream;
    if (!(stream << proof) || !(stream >> decoded) || decoded != proof ||
        stream.peek() != std::char_traits<char>::eof() ||
        !protocol::verify(pp, inputs.statement, decoded, kContext)) {
        throw std::runtime_error("proof round trip failed");
    }
    const auto samples = static_cast<double>(iterations);
    return {prove_ms / samples, verify_ms / samples, stream.view().size()};
}

// Use the current thread's CPU time for short single-thread measurements.
// Platforms without a thread CPU clock report elapsed time instead.
double now_ms() {
#ifdef CLOCK_THREAD_CPUTIME_ID
    timespec t{};
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) != 0) {
        throw std::runtime_error("cannot read thread CPU time");
    }
    return 1000.0 * t.tv_sec + 1e-6 * t.tv_nsec;
#else
    return Milliseconds(Clock::now().time_since_epoch()).count();
#endif
}

struct Samples {
    std::vector<double> prover;
    std::vector<double> verifier;
    std::size_t bytes = 0;

    void measure(const auto& pp, const auto& statement, const auto& witness, bool record) {
        const double start = now_ms();
        const auto proof = prove(pp, statement, witness, kContext);
        const double generated = now_ms();
        const bool accepted = verify(pp, statement, proof, kContext);
        const double verified = now_ms();
        if (!accepted) {
            throw std::runtime_error("paired proof verification failed");
        }
        if (record) {
            prover.push_back(generated - start);
            verifier.push_back(verified - generated);
            if (bytes == 0) {
                std::ostringstream out;
                if (!(out << proof)) {
                    throw std::runtime_error("paired proof serialization failed");
                }
                bytes = out.view().size();
            }
        }
    }

    Result result() {
        const auto median = [](std::vector<double>& values) {
            std::sort(values.begin(), values.end());
            const auto n = values.size();
            return (values[(n - 1) / 2] + values[n / 2]) / 2;
        };
        return {median(prover), median(verifier), bytes};
    }
};

// Table 3. H proves knowledge of the k openings, R bounds their values,
// and C proves the combined statement. The three costs exclude setup and encoding.
void compare_ranges(std::size_t n, std::size_t k, std::size_t iterations, std::size_t warmups) {
    namespace bp = zkp::range_proofs::bulletproof;
    namespace bpp = zkp::range_proofs::bulletproof_plus_plus;
    const auto range = bp::setup(kCurveId, kRangeBits, k);
    const auto combined = protocol::setup(range.group_ctx, range.ring_ctx,
                                          range.g, range.h, n, k, kRangeBits);
    const auto plus = protocol::setup_bp_plus_plus(range.group_ctx, range.ring_ctx,
                                                   range.g, range.h, n, k, kRangeBits);
    const auto inputs = make_workload(combined);
    bp::Statement values;
    for (const auto index : inputs.witness.indices) {
        values.commitments.push_back(inputs.statement.commitments[index]);
    }
    const bp::Witness openings{inputs.witness.randomness, inputs.witness.values};
    const bpp::Statement plus_values{values.commitments};
    const bpp::Witness plus_openings{inputs.witness.randomness, inputs.witness.values};

    // Rotate the first operation each round. Both comparisons use the same H.
    std::array<Samples, 5> samples;
    const auto run = [&](std::size_t count, bool record) {
        for (std::size_t i = 0; i < count; ++i) {
            for (std::size_t j = 0; j < samples.size(); ++j) {
                switch ((i + j) % samples.size()) {
                case 0:
                    samples[0].measure(combined.subset, inputs.statement, inputs.witness, record);
                    break;
                case 1:
                    samples[1].measure(range, values, openings, record);
                    break;
                case 2:
                    samples[2].measure(combined, inputs.statement, inputs.witness, record);
                    break;
                case 3:
                    samples[3].measure(plus.range.circuit, plus_values, plus_openings, record);
                    break;
                case 4:
                    samples[4].measure(plus, inputs.statement, inputs.witness, record);
                    break;
                }
            }
        }
    };
    run(warmups, false);
    run(iterations, true);

    const auto h = samples[0].result();
    const auto report = [&](std::string_view name, const Result& r, const Result& c) {
        std::cout << name << ',' << n << ',' << k << ',' << iterations << ',' << warmups;
        const auto row = [](auto a, auto b, auto total) {
            std::cout << ',' << a << ',' << b << ',' << total << ','
                      << static_cast<double>(total) / (a + b);
        };
        row(h.prove_ms, r.prove_ms, c.prove_ms);
        row(h.verify_ms, r.verify_ms, c.verify_ms);
        row(h.proof_bytes, r.proof_bytes, c.proof_bytes);
        std::cout << ",PASS\n";
    };
    report("BP", samples[1].result(), samples[2].result());
    report("BP++", samples[3].result(), samples[4].result());
}

}  // namespace

int main(int argc, char** argv) {
    const bool paired = argc > 1 && std::string_view(argv[1]) == "--paired";
    const int first = paired ? 2 : 1;
    if (argc > first + 2) {
        std::cerr << "Usage: " << argv[0] << " [--paired] [iterations] [warmups]\n";
        return EXIT_FAILURE;
    }
    try {
        const auto iterations = argc > first ? parse_count(argv[first], false) : 10;
        const auto warmups = argc > first + 1 ? parse_count(argv[first + 1], true) : 1;
        if (paired) {
            set_threads(1);
#ifdef CLOCK_THREAD_CPUTIME_ID
            std::cerr << "Table 3: median thread CPU time (ms)\n";
#else
            std::cerr << "Table 3: median elapsed time (ms)\n";
#endif
            std::cout << std::fixed << std::setprecision(6)
                      << "protocol,n,k,iterations,warmups,H_prove_ms,R_prove_ms,C_prove_ms,"
                         "prove_rate,H_verify_ms,R_verify_ms,C_verify_ms,verify_rate,"
                         "H_bytes,R_bytes,C_bytes,size_rate,result\n";
            for (const auto n : kStatementCounts) {
                for (const auto k : kThresholds) {
                    compare_ranges(n, k, iterations, warmups);
                }
            }
            return EXIT_SUCCESS;
        }
        std::cout << "Taihang Homogeneous Koon Range benchmark on P-256\n"
                  << "Openings and a 32-bit range proof for each selected value\n"
                  << "Physical CPU cores  " << system::get_physical_core_count() << '\n'
                  << "Warmups per operation  " << warmups << '\n'
                  << "Measured calls per operation  " << iterations << '\n'
                  << "Proof size includes stream framing. Times exclude setup and encoding.\n\n"
                  << std::setw(6) << "n" << std::setw(6) << "k" << std::setw(10) << "Threads"
                  << std::setw(14) << "Prove(ms)" << std::setw(12) << "Prove(x)"
                  << std::setw(14) << "Verify(ms)" << std::setw(12) << "Verify(x)"
                  << std::setw(16) << "Proof(bytes)" << std::setw(10) << "Status" << '\n'
                  << std::fixed << std::setprecision(3);
        for (const auto n : kStatementCounts) {
            for (const auto k : kThresholds) {
                // Keep the parameters and statement fixed for all thread counts.
                // Report the one-thread time divided by the time at the current thread count.
                set_threads(1);
                const auto pp = protocol::setup(kCurveId, n, k, kRangeBits);
                const auto inputs = make_workload(pp);
                Result baseline{};
                for (const auto threads : kThreadCounts) {
                    set_threads(threads);
                    const auto result = measure(pp, inputs, iterations, warmups);
                    if (threads == 1) {
                        baseline = result;
                    }
                    std::cout << std::setw(6) << n << std::setw(6) << k << std::setw(10) << threads
                              << std::setw(14) << result.prove_ms
                              << std::setw(12) << baseline.prove_ms / result.prove_ms
                              << std::setw(14) << result.verify_ms
                              << std::setw(12) << baseline.verify_ms / result.verify_ms
                              << std::setw(16) << result.proof_bytes
                              << std::setw(10) << "PASS" << '\n';
                }
            }
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
