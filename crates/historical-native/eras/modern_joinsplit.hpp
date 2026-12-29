#ifndef ZPOON_HISTORICAL_ERAS_MODERN_JOINSPLIT_HPP
#define ZPOON_HISTORICAL_ERAS_MODERN_JOINSPLIT_HPP

#include "adapter_common.hpp"
#include "primitives/transaction.h"
#include "proof_verifier.h"
#include "zcash/IncrementalMerkleTree.hpp"
#include <map>
#include <librustzcash.h>
#include <sodium.h>

namespace historical_eras {

// coins.cpp: the first intermediate tree shadows even an equal-root
// parent entry, and the intermediate map lives for one transaction.
class TransactionSproutAnchors {
    std::map<uint256, SproutMerkleTree> intermediates;
public:
    const SproutMerkleTree* find(const uint256& root,
                               const std::map<uint256, SproutMerkleTree>& parents) const {
        const auto local = intermediates.find(root);
        if (local != intermediates.end()) return &local->second;
        const auto parent = parents.find(root);
        return parent == parents.end() ? nullptr : &parent->second;
    }

    void remember(const uint256& root, SproutMerkleTree&& tree) {
        intermediates.emplace(root, std::move(tree));
    }
};

inline std::string SproutVerificationKey(const boost::filesystem::path& parameters) {
    // The pinned Groth16 parameters begin with the serialized verifying key.
    std::ifstream stream(parameters.string(), std::ios::binary);
    std::vector<unsigned char> key(1828);
    if (!stream.read(reinterpret_cast<char*>(key.data()), key.size()))
        throw WireError("truncated Sprout verifying key");
    const auto digest = Sha256(key);
    if (digest != "4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc")
        throw WireError("different Sprout verifying key");
    return digest;
}

inline bool VerifyJoinSplitSignature(const CTransaction& tx, const uint256& digest,
                                     uint32_t branch, bool canopy, bool compare_signatures, UniValue& observation) {
    // Same switch as 4.1.1 ContextualCheckTransaction. Do not normalize R or A.
    const auto verify = canopy ? &librustzcash_zebra_crypto_sign_verify_detached : &crypto_sign_verify_detached;
    const auto* key = tx.joinSplitPubKey.bytes;
    const auto* signature = tx.joinSplitSig.bytes;
    const bool ok = verify(signature, digest.begin(), 32, key) == 0;
    if (!ok && !compare_signatures) return false;
    observation.setObject();
    observation.pushKV("source", "sprout-signature-v1");
    observation.pushKV("format", Number(tx.fOverwintered ? tx.nVersion : 2));
    observation.pushKV("branchId", Number(branch));
    observation.pushKV("revision", canopy ? "canopy" : "pre-canopy");
    observation.pushKV("publicKey", HexStr(key, key + ED25519_VERIFICATION_KEY_LEN));
    observation.pushKV("signature", HexStr(signature, signature + ED25519_SIGNATURE_LEN));
    observation.pushKV("sighash", HexStr(digest.begin(), digest.end()));
    return ok;
}

// The C++ API consumes a JSDescription and key, not individual scalar rows.
// This is the projection of those exact arguments under the pinned Rust
// verifier's multipack convention. The implicit one belongs to the key.
inline UniValue Groth16Rows(const std::vector<unsigned char>& input) {
    UniValue rows(UniValue::VARR);
    const size_t bits = input.size() * 8;
    for (size_t start = 0; start < bits; start += 254) {
        std::array<unsigned char, 32> row = {};
        for (size_t i = 0; i < 254 && start + i < bits; ++i) {
            const size_t j = start + i;
            const unsigned bit = (input[j / 8] >> (7 - j % 8)) & 1;
            row[i / 8] |= bit << (i % 8);
        }
        rows.push_back(Hex(row));
    }
    return rows;
}

inline bool VerifySproutGroth16(const JSDescription& js, const Ed25519VerificationKey& key,
                               uint32_t branch, const std::string& vk, UniValue& observation) {
    // Never enter this SDK's checkpoint-only PHGR visitor.
    const auto* proof = boost::get<libzcash::GrothProof>(&js.proof);
    if (!proof) throw WireError("expected a V4 Sprout proof");
    const uint256 hSig = js.h_sig(key);
    std::vector<unsigned char> input;
    input.reserve(272);
    const auto append = [&](const uint256& word) { input.insert(input.end(), word.begin(), word.end()); };
    append(js.anchor);
    append(hSig);
    for (size_t i = 0; i < 2; ++i) {
        append(js.nullifiers[i]);
        append(js.macs[i]);
    }
    for (const auto& commitment : js.commitments) append(commitment);
    for (uint64_t amount : {js.vpub_old, js.vpub_new})
        for (unsigned shift = 0; shift < 64; shift += 8) input.push_back(amount >> shift);
    ProofVerifier verifier = ProofVerifier::Strict();
    if (!verifier.VerifySprout(js, key)) return false;
    const auto wire = [](const uint256& word) { return HexStr(word.begin(), word.end()); };
    observation.setObject();
    observation.pushKV("source", "sprout-proof-v1");
    observation.pushKV("format", Number(SAPLING_TX_VERSION));
    observation.pushKV("branchId", Number(branch));
    observation.pushKV("revision", "groth16");
    observation.pushKV("keySha256", vk);
    observation.pushKV("proof", Hex(*proof));
    observation.pushKV("hSig", wire(hSig));
    observation.pushKV("hSigPersonalization", HexStr(std::string("ZcashComputehSig")));
    observation.pushKV("hSigMessage", wire(js.randomSeed) + wire(js.nullifiers[0]) + wire(js.nullifiers[1]) +
                       HexStr(key.bytes, key.bytes + ED25519_VERIFICATION_KEY_LEN));
    observation.pushKV("publicBytes", Hex(input));
    observation.pushKV("inputs", Groth16Rows(input));
    return true;
}

} // namespace historical_eras
#endif
