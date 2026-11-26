#ifndef ZPOON_HISTORICAL_ERAS_EQUIHASH_MINING_HPP
#define ZPOON_HISTORICAL_ERAS_EQUIHASH_MINING_HPP

#include <atomic>
#include <exception>
#include <limits>
#include <mutex>
#include <thread>

namespace historical_eras {

struct SourceEquihashSolver {
    template<typename HashState, typename Valid, typename Cancelled>
    void operator()(const Consensus::Params& consensus, HashState& state,
                    const Valid& valid, const Cancelled& cancelled) const {
        if (consensus.nEquihashN == 200 && consensus.nEquihashK == 9) {
            Equihash<200, 9> solver;
            solver.OptimisedSolve(state, valid, cancelled);
        } else if (consensus.nEquihashN == 48 && consensus.nEquihashK == 5) {
            Equihash<48, 5> solver;
            solver.OptimisedSolve(state, valid, cancelled);
        } else {
            throw WireError("unsupported genuine source Equihash solver");
        }
    }
};

// Each worker owns its source solver and hash state. Nonce strides partition the
// original search domain; only a genuine source solution meeting nBits can win.
template<typename HashState, typename Update, typename Solve = SourceEquihashSolver>
static void MineEquihashHeader(CBlock& block, const Consensus::Params& consensus,
                               uint64_t seed, Update update, Solve solve = {}) {
    block.nSolution.clear();
    arith_uint256 target;
    target.SetCompact(block.nBits);
    HashState base;
    EhInitialiseState(consensus.nEquihashN, consensus.nEquihashK, base);
    CEquihashInput input(block);
    CDataStream encoded(SER_NETWORK, PROTOCOL_VERSION);
    encoded << input;
    if (encoded.empty()) throw WireError("cannot serialize source Equihash input");
    update(base, reinterpret_cast<const unsigned char*>(&encoded[0]), encoded.size());
    const CBlockHeader header = block.GetBlockHeader();
    const unsigned int available = std::max(1U, std::thread::hardware_concurrency());
    const unsigned int workers = consensus.nEquihashN == 200 ? std::min(4U, available) : 1U;
    std::atomic<bool> stopped(false);
    std::exception_ptr error;
    std::mutex error_mutex;
    const auto work = [&](unsigned int worker) {
        try {
            if (worker > std::numeric_limits<uint64_t>::max() - seed) return;
            CBlockHeader candidate = header;
            uint64_t nonce = seed + worker;
            while (!stopped.load(std::memory_order_relaxed)) {
                candidate.nNonce = ArithToUint256(arith_uint256(nonce));
                HashState state = base;
                update(state, candidate.nNonce.begin(), candidate.nNonce.size());
                const auto valid = [&](std::vector<unsigned char> solution) {
                    candidate.nSolution = std::move(solution);
                    if (UintToArith256(candidate.GetHash()) > target) return false;
                    bool expected = false;
                    if (stopped.compare_exchange_strong(expected, true)) {
                        block.nNonce = candidate.nNonce;
                        block.nSolution = std::move(candidate.nSolution);
                    }
                    return true;
                };
                const auto cancelled = [&](EhSolverCancelCheck) {
                    return stopped.load(std::memory_order_relaxed);
                };
                solve(consensus, state, valid, cancelled);
                if (nonce > std::numeric_limits<uint64_t>::max() - workers) return;
                nonce += workers;
            }
        } catch (const EhSolverCancelledException&) {
            // The source solver cancels only after another worker wins or fails.
            if (!stopped.load()) {
                std::lock_guard<std::mutex> lock(error_mutex);
                if (!error) error = std::current_exception();
                stopped.store(true);
            }
        } catch (...) {
            std::lock_guard<std::mutex> lock(error_mutex);
            if (!error) error = std::current_exception();
            stopped.store(true);
        }
    };
    if (workers == 1) {
        work(0);
    } else {
        std::vector<std::thread> threads;
        threads.reserve(workers);
        try {
            for (unsigned int worker = 0; worker < workers; ++worker) threads.emplace_back(work, worker);
        } catch (...) {
            stopped.store(true);
            for (std::thread& thread : threads) thread.join();
            throw;
        }
        for (std::thread& thread : threads) thread.join();
    }
    if (error) std::rethrow_exception(error);
    if (block.nSolution.empty()) throw WireError("source Equihash nonce domain exhausted");
}

} // namespace historical_eras
#endif
