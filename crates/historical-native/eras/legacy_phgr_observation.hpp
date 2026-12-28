#ifndef ZPOON_LEGACY_PHGR_OBSERVATION_HPP
#define ZPOON_LEGACY_PHGR_OBSERVATION_HPP

#include "adapter_common.hpp"
#include "uint256.h"

namespace historical_eras {

static constexpr char kPhgrKeySha256[] =
    "4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82";

// Entered only by the primitive job, not by oracle/prover calls. The generated
// pinned translation unit reports the actual hash call and actual witness_map
// output immediately before the Strict verifier consumes it.
struct PhgrObservation {
    UniValue fields{UniValue::VOBJ};
    bool captured_input = false;
};

inline PhgrObservation*& CurrentPhgrObservation() {
    static thread_local PhgrObservation* current = nullptr;
    return current;
}

class ObservePhgrCall {
public:
    explicit ObservePhgrCall(PhgrObservation& observation) { CurrentPhgrObservation() = &observation; }
    ~ObservePhgrCall() { CurrentPhgrObservation() = nullptr; }
    ObservePhgrCall(const ObservePhgrCall&) = delete;
    ObservePhgrCall& operator=(const ObservePhgrCall&) = delete;
};

inline void CheckLoadedPhgrKey(const std::string& bytes) {
    if (Sha256(std::vector<unsigned char>(bytes.begin(), bytes.end())) != kPhgrKeySha256)
        throw WireError("unsupported Sprout verification key bytes");
}

inline void ObservePhgrHsig(const unsigned char* personalization, size_t width,
                           const std::vector<unsigned char>& message, const uint256& digest) {
    if (auto* capture = CurrentPhgrObservation()) {
        capture->fields.pushKV("hSigPersonalization", HexStr(personalization, personalization + width));
        capture->fields.pushKV("hSigMessage", Hex(message));
        capture->fields.pushKV("hSig", HexStr(digest.begin(), digest.end()));
    }
}

inline void ObservePhgrPublicBits(const std::vector<bool>& bits) {
    if (auto* capture = CurrentPhgrObservation()) {
        std::vector<unsigned char> bytes(bits.size() / 8);
        for (size_t i = 0; i < bits.size(); ++i)
            if (bits[i]) bytes[i / 8] |= 1u << (7 - i % 8);
        capture->fields.pushKV("publicBytes", Hex(bytes));
    }
}

template <class Input>
void ObservePhgrInputs(const Input& input) {
    if (auto* capture = CurrentPhgrObservation()) {
        UniValue inputs(UniValue::VARR);
        for (const auto& scalar : input) {
            const auto digits = scalar.as_bigint();
            std::array<unsigned char, 32> bytes{};
            for (size_t i = 0; i < bytes.size(); ++i)
                for (size_t bit = 0; bit < 8; ++bit)
                    if (digits.test_bit(i * 8 + bit)) bytes[i] |= 1u << bit;
            inputs.push_back(Hex(bytes));
        }
        capture->fields.pushKV("inputs", inputs);
        capture->captured_input = true;
    }
}

} // namespace historical_eras
#endif
