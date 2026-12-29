// Full-state early-era provider for the pinned zcashd 2.0.7 source. Its
// verifier is authoritative for PHGR only; Sapling-era support here is raw
// decoded-byte observation, not Sapling or Groth16 verification.
#if defined(HAVE_CONFIG_H)
#include "config/bitcoin-config.h"
#endif

#include "adapter_common.hpp"
#include "legacy_phgr_observation.hpp"

#include <climits>
#include <limits>
#include <map>
#include <set>

#include <boost/variant/get.hpp>
#include <libsnark/common/profiling.hpp>
#include <sodium.h>

#include "arith_uint256.h"
#include "consensus/upgrades.h"
#include "crypto/equihash.h"
#include "crypto/sha256.h"
#include "hash.h"
#include "key.h"
#include "pow.h"
#include "primitives/block.h"
#include "script/interpreter.h"
#include "streams.h"
#include "version.h"
#include "zcash/JoinSplit.hpp"
#include "zcash/IncrementalMerkleTree.hpp"
#include "zcash/Proof.hpp"
#define ZPOON_LEGACY_SAPLING_CM
#include "transaction_projection.hpp"
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
#include "chain.h"
#include "chainparams.h"
#include "consensus/validation.h"
#include "librustzcash.h"
#include "main.h"
#include "txdb.h"
#include "util.h"
#include "oracle_tracking.hpp"
#include "equihash_mining.hpp"

extern ZCJoinSplit* pzcashParams;
#else
unsigned int GetLegacySigOpCount(const CTransaction& tx);
void LoadLegacyPhgr(const std::string& path);
bool VerifyLegacyPhgr(const JSDescription& jsdesc, libzcash::ProofVerifier& verifier, const uint256& joinSplitPubKey);
#endif

namespace {
using namespace historical_eras;
static const char* const kSourcePin = "0512e9eb00f97172346e0fac854625d59771e4f7";
struct ParsedBlock {
    CBlock block;
    std::vector<unsigned char> raw;
    std::vector<std::pair<size_t, size_t> > transaction_spans;
    std::string raw_sha256;
};

static const uint32_t kOverwinterV3Header = 0x80000003;
static const uint32_t kOverwinterV3GroupId = 0x03C48270;
static const uint32_t kSaplingV4Header = 0x80000004;
static const uint32_t kSaplingV4GroupId = 0x892F2085;
static const size_t kMaxSignatureDigestContexts = 4096;
static const size_t kMaxSignatureDigestScript = 100000;

static_assert(sizeof(int) * CHAR_BIT == 32 && INT_MIN == (-2147483647 - 1) && INT_MAX == 2147483647,
              "SignatureHash nHashType ABI must be a signed 32-bit int");
static_assert(sizeof(unsigned int) * CHAR_BIT == 32 && UINT_MAX == UINT32_MAX,
              "SignatureHash nIn ABI must be a 32-bit unsigned int");
static_assert(sizeof(CAmount) * CHAR_BIT == 64 && std::numeric_limits<CAmount>::is_signed &&
                  std::numeric_limits<CAmount>::min() == INT64_MIN &&
                  std::numeric_limits<CAmount>::max() == INT64_MAX,
              "SignatureHash amount ABI must be a signed 64-bit CAmount");

class SignatureDigestRefusal : public std::runtime_error {
public:
    SignatureDigestRefusal(const std::string& kind, const std::string& code)
        : std::runtime_error(code), kind(kind), code(code) {}
    const std::string kind;
    const std::string code;
};

static int NativeHashType(uint32_t raw) {
    const int native = raw <= static_cast<uint32_t>(INT_MAX)
        ? static_cast<int>(raw)
        : INT_MIN + static_cast<int>(raw - 0x80000000u);
    const uint32_t restored = native >= 0
        ? static_cast<uint32_t>(native)
        : native == INT_MIN
            ? 0x80000000u
            : 0x80000000u + static_cast<uint32_t>(native - INT_MIN);
    if (restored != raw) throw SignatureDigestRefusal("context", "native-hash-type-abi");
    return native;
}
static std::vector<unsigned char> Encode(const CBlock& block) { CDataStream stream(SER_NETWORK, PROTOCOL_VERSION); stream << block; return std::vector<unsigned char>(stream.begin(), stream.end()); }
static std::vector<unsigned char> Encode(const CBlockHeader& header) { CDataStream stream(SER_NETWORK, PROTOCOL_VERSION); stream << header; return std::vector<unsigned char>(stream.begin(), stream.end()); }
static std::vector<unsigned char> Encode(const CTransaction& tx) { CDataStream stream(SER_NETWORK, PROTOCOL_VERSION); stream << tx; return std::vector<unsigned char>(stream.begin(), stream.end()); }
static std::vector<unsigned char> Encode(const SproutMerkleTree& tree) { CDataStream stream(SER_NETWORK, PROTOCOL_VERSION); stream << tree; return std::vector<unsigned char>(stream.begin(), stream.end()); }
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
static std::vector<unsigned char> Encode(const SaplingMerkleTree& tree) { CDataStream stream(SER_NETWORK, PROTOCOL_VERSION); stream << tree; return std::vector<unsigned char>(stream.begin(), stream.end()); }
#endif
template <typename T>
static std::vector<unsigned char> EncodeWire(const T& value, int version = PROTOCOL_VERSION) { CDataStream stream(SER_NETWORK, version); stream << value; return std::vector<unsigned char>(stream.begin(), stream.end()); }
static std::vector<unsigned char> EncodeJoinSplit(const JSDescription& value, uint32_t header) { CDataStream stream(SER_NETWORK, static_cast<int>(header)); stream << value; return std::vector<unsigned char>(stream.begin(), stream.end()); }
static uint256 Hash32(const UniValue& value, const char* label) { const std::string text = String(value, label); if (!LowerHex(text, 32)) throw WireError(std::string(label) + " must be Hash32"); return uint256S(text); }
static void ReadBlockWithTransactionSpans(CDataStream& stream, ParsedBlock& out) {
    // Same header/count/transaction reader as CBlock::SerializationOp, but
    // keep the consumed intervals to compare against the original encoding.
    stream >> static_cast<CBlockHeader&>(out.block);
    const uint64_t count = ReadCompactSize(stream);
    if (count > stream.size() / 10) // Smallest native transaction encoding.
        throw WireError("rawBlock transaction count exceeds remaining bytes");
    out.block.vtx.resize(static_cast<size_t>(count));
    out.transaction_spans.reserve(static_cast<size_t>(count));
    for (CTransaction& transaction : out.block.vtx) {
        const size_t start = out.raw.size() - stream.size();
        stream >> transaction;
        out.transaction_spans.emplace_back(start, out.raw.size() - stream.size());
    }
}
static ParsedBlock ParseBlock(const UniValue& raw, bool require_exact_serialization = true) {
    ParsedBlock out;
    out.raw = HexBytes(raw, "rawBlock", kMaxRawBlock, false);
    try {
        CDataStream stream(out.raw, SER_NETWORK, PROTOCOL_VERSION);
        if (require_exact_serialization)
            stream >> out.block;
        else
            ReadBlockWithTransactionSpans(stream, out);
        if (!stream.empty())
            throw WireError("rawBlock has trailing bytes");
        if (require_exact_serialization && Encode(out.block) != out.raw)
            throw WireError("rawBlock did not round-trip exactly");
    } catch (const WireError&) {
        throw;
    } catch (const std::exception& error) {
        throw WireError(std::string("rawBlock parse failed: ") + error.what());
    }
    out.raw_sha256 = Sha256(out.raw);
    return out;
}
static ParsedBlock ParseBlock(const CBlock& block) {
    ParsedBlock out;
    out.block = block;
    out.raw = Encode(block);
    out.raw_sha256 = Sha256(out.raw);
    return out;
}

static int Activation(const UniValue& activations, const char* field) {
    const UniValue& value = Field(activations, field);
    return value.isNull() ? Consensus::NetworkUpgrade::NO_ACTIVATION_HEIGHT
                          : static_cast<int>(Natural(value, field, INT32_MAX));
}
static bool AtOrAfter(const Profile& profile, uint64_t height, const char* upgrade) {
    const UniValue& value = Field(profile.Activations(), upgrade);
    return !value.isNull() && height >= Natural(value, upgrade, UINT32_MAX);
}
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
class ChainParamsAccess : public CChainParams {
public:
    static Consensus::Params CChainParams::* ConsensusSlot() { return &ChainParamsAccess::consensus; }
    static CBlock CChainParams::* GenesisSlot() { return &ChainParamsAccess::genesis; }
    static CMessageHeader::MessageStartChars CChainParams::* MagicSlot() { return &ChainParamsAccess::pchMessageStart; }
    static std::vector<unsigned char> (CChainParams::* Base58Slot())[MAX_BASE58_TYPES] { return &ChainParamsAccess::base58Prefixes; }
    static std::string (CChainParams::* Bech32Slot())[MAX_BECH32_TYPES] { return &ChainParamsAccess::bech32HRPs; }
    static std::vector<std::string> CChainParams::* FoundersSlot() { return &ChainParamsAccess::vFoundersRewardAddress; }
    static std::string CChainParams::* CurrencySlot() { return &ChainParamsAccess::strCurrencyUnits; }
    static uint32_t CChainParams::* CoinTypeSlot() { return &ChainParamsAccess::bip44CoinType; }
    static CCheckpointData CChainParams::* CheckpointsSlot() { return &ChainParamsAccess::checkpointData; }
    static CAmount CChainParams::* SproutCheckpointHeightSlot() { return &ChainParamsAccess::nSproutValuePoolCheckpointHeight; }
    static CAmount CChainParams::* SproutCheckpointBalanceSlot() { return &ChainParamsAccess::nSproutValuePoolCheckpointBalance; }
    static uint256 CChainParams::* SproutCheckpointHashSlot() { return &ChainParamsAccess::hashSproutValuePoolCheckpointBlock; }
    static bool CChainParams::* Zip209Slot() { return &ChainParamsAccess::fZIP209Enabled; }
};
static void CheckProjection(const Profile& profile, const CChainParams& params) {
    const ParsedBlock source = ParseBlock(params.GenesisBlock());
    const UniValue& genesis = profile.Genesis();
    if (source.block.GetHash().GetHex() != String(Field(genesis, "blockHash"), "genesis.blockHash") ||
        source.raw_sha256 != String(Field(genesis, "rawSha256"), "genesis.rawSha256") ||
        Hex(source.raw) != String(Field(genesis, "rawHex"), "genesis.rawHex"))
        throw WireError("profile genesis does not match selected source genesis");
    SproutMerkleTree sprout; SaplingMerkleTree sapling;
    if (sprout.root().GetHex() != String(Field(genesis, "emptySproutRoot"), "genesis.emptySproutRoot") ||
        sapling.root().GetHex() != String(Field(genesis, "emptySaplingRoot"), "genesis.emptySaplingRoot") ||
        Hex(Encode(sprout)) != String(Field(genesis, "emptySproutFrontier"), "genesis.emptySproutFrontier") ||
        Hex(Encode(sapling)) != String(Field(genesis, "emptySaplingFrontier"), "genesis.emptySaplingFrontier"))
        throw WireError("profile empty tree projection disagrees with source");
    UniValue magic_value(String(Field(profile.document["network"], "magic"), "network.magic"));
    const std::vector<unsigned char> magic = HexBytes(magic_value, "network.magic", 4, false);
    if (!std::equal(magic.begin(), magic.end(), params.MessageStart())) throw WireError("profile network magic does not match selected source network");
    const UniValue& founders = Field(profile.Subsidy(), "founders");
    const std::vector<std::string>& source_founders = params.*ChainParamsAccess::FoundersSlot();
    if (founders.size() != source_founders.size()) throw WireError("profile founders table does not match selected source network");
    for (size_t i = 0; i < founders.size(); ++i) if (String(Field(founders[i], "address"), "founder.address") != source_founders[i]) throw WireError("profile founders address does not match selected source network");
}
static void Configure(const Profile& profile) {
    if (profile.Mainnet()) { SelectParams(CBaseChainParams::MAIN); CheckProjection(profile, Params()); return; }
    SelectParams(CBaseChainParams::REGTEST);
    CChainParams& selected = Params(CBaseChainParams::REGTEST);
    if (profile.address_network != "testnet" && profile.address_network != "mainnet") throw WireError("configured profile has unsupported address network");
    const CChainParams& addresses = Params(profile.address_network == "testnet" ? CBaseChainParams::TESTNET : CBaseChainParams::MAIN);
    for (size_t i = 0; i < CChainParams::MAX_BASE58_TYPES; ++i) (selected.*ChainParamsAccess::Base58Slot())[i] = (addresses.*ChainParamsAccess::Base58Slot())[i];
    for (size_t i = 0; i < CChainParams::MAX_BECH32_TYPES; ++i) (selected.*ChainParamsAccess::Bech32Slot())[i] = (addresses.*ChainParamsAccess::Bech32Slot())[i];
    selected.*ChainParamsAccess::CurrencySlot() = addresses.*ChainParamsAccess::CurrencySlot();
    selected.*ChainParamsAccess::CoinTypeSlot() = addresses.*ChainParamsAccess::CoinTypeSlot();
    selected.*ChainParamsAccess::GenesisSlot() = ParseBlock(Field(profile.Genesis(), "rawHex")).block;
    UniValue magic_value(String(Field(Field(profile.document, "network"), "magic"), "network.magic"));
    const std::vector<unsigned char> magic = HexBytes(magic_value, "network.magic", 4, false);
    std::copy(magic.begin(), magic.end(), selected.*ChainParamsAccess::MagicSlot());
    selected.*ChainParamsAccess::CheckpointsSlot() = CCheckpointData();
    Consensus::Params& consensus = selected.*ChainParamsAccess::ConsensusSlot();
    const UniValue& pow = profile.Pow(); const UniValue& subsidy = profile.Subsidy(); const UniValue& activations = profile.Activations();
    consensus.nEquihashN = static_cast<unsigned int>(Natural(Field(pow, "equihashN"), "pow.equihashN", UINT32_MAX)); consensus.nEquihashK = static_cast<unsigned int>(Natural(Field(pow, "equihashK"), "pow.equihashK", UINT32_MAX)); consensus.powLimit = uint256S(String(Field(pow, "powLimit"), "pow.powLimit")); consensus.nPowAveragingWindow = static_cast<int64_t>(Natural(Field(pow, "averagingWindow"), "pow.averagingWindow", INT64_MAX)); consensus.nPowMaxAdjustUp = static_cast<int64_t>(Natural(Field(pow, "maxAdjustUp"), "pow.maxAdjustUp", INT64_MAX)); consensus.nPowMaxAdjustDown = static_cast<int64_t>(Natural(Field(pow, "maxAdjustDown"), "pow.maxAdjustDown", INT64_MAX)); consensus.nPreBlossomPowTargetSpacing = static_cast<int64_t>(Natural(Field(pow, "preBlossomSpacing"), "pow.preBlossomSpacing", INT64_MAX)); consensus.nPostBlossomPowTargetSpacing = static_cast<int64_t>(Natural(Field(pow, "postBlossomSpacing"), "pow.postBlossomSpacing", INT64_MAX));
    const UniValue& min = Field(pow, "minDifficultyAfterParentHeight"); consensus.nPowAllowMinDifficultyBlocksAfterHeight = min.isNull() ? boost::none : boost::optional<uint32_t>(static_cast<uint32_t>(Natural(min, "pow.minDifficultyAfterParentHeight", UINT32_MAX)));
    if (Bool(Field(pow, "noRetargeting"), "pow.noRetargeting")) throw WireError("2.0.7 has no profile-addressable noRetargeting field");
    consensus.nSubsidySlowStartInterval = static_cast<int>(Natural(Field(subsidy, "slowStartInterval"), "subsidy.slowStartInterval", INT32_MAX)); consensus.nPreBlossomSubsidyHalvingInterval = static_cast<int>(Natural(Field(subsidy, "preBlossomHalvingInterval"), "subsidy.preBlossomHalvingInterval", INT32_MAX)); consensus.nPostBlossomSubsidyHalvingInterval = static_cast<int>(Natural(Field(subsidy, "postBlossomHalvingInterval"), "subsidy.postBlossomHalvingInterval", INT32_MAX)); consensus.fCoinbaseMustBeProtected = Bool(Field(subsidy, "coinbaseMustBeShielded"), "subsidy.coinbaseMustBeShielded");
    std::vector<std::string> founders; const UniValue& configured_founders = Field(subsidy, "founders");
    for (size_t i = 0; i < configured_founders.size(); ++i) founders.push_back(String(Field(configured_founders[i], "address"), "founder.address"));
    selected.*ChainParamsAccess::FoundersSlot() = founders;
    const UniValue& exceptions = profile.Exceptions(); selected.*ChainParamsAccess::Zip209Slot() = Bool(Field(exceptions, "zip209Enabled"), "exceptions.zip209Enabled");
    const UniValue& sprout_checkpoint = Field(exceptions, "sproutBalanceCheckpoint");
    if (sprout_checkpoint.isNull()) { selected.*ChainParamsAccess::SproutCheckpointHeightSlot() = 0; selected.*ChainParamsAccess::SproutCheckpointBalanceSlot() = 0; selected.*ChainParamsAccess::SproutCheckpointHashSlot() = uint256(); }
    else { selected.*ChainParamsAccess::SproutCheckpointHeightSlot() = static_cast<CAmount>(Natural(Field(sprout_checkpoint, "height"), "checkpoint.height", INT32_MAX)); selected.*ChainParamsAccess::SproutCheckpointBalanceSlot() = static_cast<CAmount>(Integer(Field(sprout_checkpoint, "value"), "checkpoint.value")); selected.*ChainParamsAccess::SproutCheckpointHashSlot() = uint256S(String(Field(sprout_checkpoint, "blockHash"), "checkpoint.blockHash")); }
    consensus.hashGenesisBlock = selected.GenesisBlock().GetHash();
    consensus.nMinimumChainWork.SetNull();
    consensus.vUpgrades[Consensus::UPGRADE_OVERWINTER].nActivationHeight = Activation(activations, "overwinter"); consensus.vUpgrades[Consensus::UPGRADE_SAPLING].nActivationHeight = Activation(activations, "sapling"); consensus.vUpgrades[Consensus::UPGRADE_BLOSSOM].nActivationHeight = Activation(activations, "blossom");
    CheckProjection(profile, selected);
}
class Parameters {
public:
    Parameters(const Profile& profile, const std::string& directory) : active(false) {
        Configure(profile);
        if (init_and_check_sodium() == -1) throw WireError("libsodium initialization failed");
        ECC_Start();
        try {
            const boost::filesystem::path params(directory);
            for (const ParameterFile& item : profile.parameters) (void)profile.ParameterPath(params, item.name);
            const boost::filesystem::path vk = params / "sprout-verifying.key", pk = params / "sprout-proving.key";
            libsnark::inhibit_profiling_info = true; libsnark::inhibit_profiling_counters = true;
            pzcashParams = ZCJoinSplit::Prepared(vk.string(), pk.string());
            if (pzcashParams == NULL) throw WireError("Sprout parameter preparation failed");
            const auto spend = (params / "sapling-spend.params").native();
            const auto output = (params / "sapling-output.params").native();
            const auto sprout = (params / "sprout-groth16.params").native();
            librustzcash_init_zksnark_params(
                reinterpret_cast<const codeunit*>(spend.c_str()), spend.size(),
                "8270785a1a0d0bc77196f000ee6d221c9c9894f55307bd9357c3f0105d31ca63991ab91324160d8f53e2bbd3c2633a6eb8bdf5205d822e7f3f73edac51b2b70c",
                reinterpret_cast<const codeunit*>(output.c_str()), output.size(),
                "657e3d38dbb5cb5e7dd2970e8b03d69b4787dd907285b5a7f0790dcc8072f60bf593b32cc2d1c030e00ff5ae64bf84c5c3beb84ddc841d48264b4a171744d028",
                reinterpret_cast<const codeunit*>(sprout.c_str()), sprout.size(),
                "e9b238411bd6c0ec4791e9d04245ec350c9c5744f5610dfcce4365d5ca49dfefd5054e371842b3f88fa1b9d7e8e075249b3ebabd167fa8b0f3161292d36c180a");
            active = true;
        } catch (...) { delete pzcashParams; pzcashParams = NULL; ECC_Stop(); throw; }
    }
    ~Parameters() { if (pzcashParams != NULL) { delete pzcashParams; pzcashParams = NULL; } if (active) ECC_Stop(); }
    const CChainParams& chainparams() const { return Params(); }
    const Consensus::Params& consensus() const { return chainparams().GetConsensus(); }
    const CBlock& genesis() const { return chainparams().GenesisBlock(); }
    bool verify(const JSDescription& js, libzcash::ProofVerifier& verifier, const uint256& public_key) const {
        return js.Verify(*pzcashParams, verifier, public_key);
    }
private: bool active; ECCVerifyHandle verify_handle;
};
#else
#include "legacy_primitives_parameters.hpp"
#endif
static UniValue ProjectHeader(const ParsedBlock& parsed) {
    const CBlockHeader header = parsed.block.GetBlockHeader();
    const std::vector<unsigned char> raw = Encode(header);
    UniValue out(UniValue::VOBJ);
    out.pushKV("rawVersion", Number(static_cast<uint64_t>(static_cast<uint32_t>(header.nVersion))));
    out.pushKV("hash", header.GetHash().GetHex());
    out.pushKV("parentHash", header.hashPrevBlock.GetHex());
    out.pushKV("merkleRoot", header.hashMerkleRoot.GetHex());
    out.pushKV("commitment", header.hashFinalSaplingRoot.GetHex());
    out.pushKV("time", Number(static_cast<uint64_t>(header.nTime)));
    out.pushKV("nBits", Number(static_cast<uint64_t>(header.nBits)));
    out.pushKV("nonce", HexStr(header.nNonce.begin(), header.nNonce.end()));
    out.pushKV("solution", Hex(header.nSolution));
    out.pushKV("rawSize", Number(static_cast<uint64_t>(raw.size())));
    out.pushKV("rawHex", Hex(raw));
    return out;
}

static std::vector<unsigned char> Slice(const std::vector<unsigned char>& raw, size_t start, size_t width, const char* label) {
    if (start > raw.size() || width > raw.size() - start) throw WireError(std::string("native serialized ") + label + " has unexpected extent");
    return std::vector<unsigned char>(raw.begin() + start, raw.begin() + start + width);
}
static void RequireSlice(const std::vector<unsigned char>& raw, size_t start, const std::vector<unsigned char>& value, const char* label) {
    if (Slice(raw, start, value.size(), label) != value) throw WireError(std::string("native serialized field disagrees for ") + label);
}
static UniValue BytesField(const std::vector<unsigned char>& value) {
    UniValue out(UniValue::VOBJ);
    out.pushKV("wireHex", Hex(value));
    out.pushKV("bytes", Number(static_cast<uint64_t>(value.size())));
    return out;
}
static UniValue UInt32Field(uint32_t value, const std::vector<unsigned char>& wire, const char* label) {
    if (wire.size() != 4) throw WireError(std::string("native serialized ") + label + " does not have UInt32 width");
    const uint32_t decoded = static_cast<uint32_t>(wire[0]) | (static_cast<uint32_t>(wire[1]) << 8) |
        (static_cast<uint32_t>(wire[2]) << 16) | (static_cast<uint32_t>(wire[3]) << 24);
    if (decoded != value) throw WireError(std::string("native serialized ") + label + " does not match its native value");
    UniValue out(UniValue::VOBJ);
    out.pushKV("value", Number(static_cast<uint64_t>(value)));
    out.pushKV("wireHex", Hex(wire));
    return out;
}
static void CheckI64Wire(CAmount value, const std::vector<unsigned char>& wire, const char* label) {
    if (wire.size() != 8) throw WireError(std::string("native serialized ") + label + " does not have i64 width");
    uint64_t word = 0;
    for (size_t i = 0; i < wire.size(); ++i) word |= static_cast<uint64_t>(wire[i]) << (8 * i);
    const int64_t decoded = word <= static_cast<uint64_t>(INT64_MAX)
        ? static_cast<int64_t>(word)
        : -static_cast<int64_t>(~word) - 1;
    if (decoded != static_cast<int64_t>(value))
        throw WireError(std::string("native serialized ") + label + " does not match its native value");
}
static UniValue HashField(const uint256& value) {
    UniValue out = BytesField(EncodeWire(value));
    out.pushKV("displayHex", value.GetHex());
    return out;
}
static UniValue AmountField(CAmount value) {
    const std::vector<unsigned char> raw = EncodeWire(value);
    if (raw.size() != 8) throw WireError("native CAmount serialization width changed");
    UniValue out = BytesField(raw);
    out.pushKV("sourceUnsigned", Number(static_cast<uint64_t>(value)));
    out.pushKV("nativeCAmount", Number(static_cast<int64_t>(value)));
    return out;
}
template <size_t N>
static UniValue HashFields(const std::array<uint256, N>& values) {
    UniValue out(UniValue::VARR);
    for (const uint256& value : values) out.push_back(HashField(value));
    return out;
}
template <typename Array>
static UniValue ByteFields(const Array& values) {
    UniValue out(UniValue::VARR);
    for (const auto& value : values) out.push_back(BytesField(EncodeWire(value)));
    return out;
}
static UniValue ProjectJoinSplit(const JSDescription& description, uint32_t header, size_t index) {
    const std::vector<unsigned char> raw = EncodeJoinSplit(description, header);
    if (raw.size() != 1802) throw WireError("native JoinSplit serialization is not BCTV14 width");
    RequireSlice(raw, 0, EncodeWire(description.vpub_old), "vpubOld");
    RequireSlice(raw, 8, EncodeWire(description.vpub_new), "vpubNew");
    RequireSlice(raw, 16, EncodeWire(description.anchor), "anchor");
    RequireSlice(raw, 48, EncodeWire(description.nullifiers), "nullifiers");
    RequireSlice(raw, 112, EncodeWire(description.commitments), "commitments");
    RequireSlice(raw, 176, EncodeWire(description.ephemeralKey), "ephemeralKey");
    RequireSlice(raw, 208, EncodeWire(description.randomSeed), "randomSeed");
    RequireSlice(raw, 240, EncodeWire(description.macs), "macs");
    RequireSlice(raw, 600, EncodeWire(description.ciphertexts), "ciphertexts");
    UniValue out(UniValue::VOBJ);
    out.pushKV("index", Number(static_cast<uint64_t>(index)));
    out.pushKV("wireHex", Hex(raw));
    out.pushKV("wireSize", Number(static_cast<uint64_t>(raw.size())));
    out.pushKV("vpubOld", AmountField(description.vpub_old));
    out.pushKV("vpubNew", AmountField(description.vpub_new));
    out.pushKV("anchor", HashField(description.anchor));
    out.pushKV("nullifiers", HashFields(description.nullifiers));
    out.pushKV("commitments", HashFields(description.commitments));
    out.pushKV("ephemeralKey", HashField(description.ephemeralKey));
    out.pushKV("randomSeed", HashField(description.randomSeed));
    out.pushKV("macs", HashFields(description.macs));
    out.pushKV("proof", BytesField(Slice(raw, 304, 296, "proof")));
    out.pushKV("ciphertexts", ByteFields(description.ciphertexts));
    return out;
}
static UniValue ProjectGroth16JoinSplit(const JSDescription& description, uint32_t header, size_t index,
                                        const std::vector<unsigned char>& transaction, size_t transaction_offset) {
    const std::vector<unsigned char> raw = EncodeJoinSplit(description, header);
    if (raw.size() != 1698) throw WireError("native JoinSplit serialization is not Groth16 width");
    const libzcash::GrothProof* proof = boost::get<libzcash::GrothProof>(&description.proof);
    if (proof == NULL) throw WireError("V4 JoinSplit does not hold a Groth16 proof");
    const std::vector<unsigned char> proof_wire = EncodeWire(*proof);
    if (proof_wire.size() != 192) throw WireError("native Groth16 JoinSplit proof does not have fixed width");
    RequireSlice(raw, 0, EncodeWire(description.vpub_old), "Groth16 vpubOld");
    RequireSlice(raw, 8, EncodeWire(description.vpub_new), "Groth16 vpubNew");
    RequireSlice(raw, 16, EncodeWire(description.anchor), "Groth16 anchor");
    RequireSlice(raw, 48, EncodeWire(description.nullifiers), "Groth16 nullifiers");
    RequireSlice(raw, 112, EncodeWire(description.commitments), "Groth16 commitments");
    RequireSlice(raw, 176, EncodeWire(description.ephemeralKey), "Groth16 ephemeralKey");
    RequireSlice(raw, 208, EncodeWire(description.randomSeed), "Groth16 randomSeed");
    RequireSlice(raw, 240, EncodeWire(description.macs), "Groth16 macs");
    RequireSlice(raw, 304, proof_wire, "Groth16 proof");
    RequireSlice(transaction, transaction_offset, raw, "V4 Groth16 JoinSplit");
    UniValue out(UniValue::VOBJ);
    out.pushKV("index", Number(static_cast<uint64_t>(index)));
    out.pushKV("wireHex", Hex(raw));
    out.pushKV("wireSize", Number(static_cast<uint64_t>(raw.size())));
    out.pushKV("vpubOld", AmountField(description.vpub_old));
    out.pushKV("vpubNew", AmountField(description.vpub_new));
    out.pushKV("anchor", HashField(description.anchor));
    out.pushKV("nullifiers", HashFields(description.nullifiers));
    out.pushKV("commitments", HashFields(description.commitments));
    out.pushKV("ephemeralKey", HashField(description.ephemeralKey));
    out.pushKV("randomSeed", HashField(description.randomSeed));
    out.pushKV("macs", HashFields(description.macs));
    out.pushKV("proof", BytesField(proof_wire));
    out.pushKV("ciphertexts", ByteFields(description.ciphertexts));
    return out;
}
static UniValue ProjectSaplingSpend(const SpendDescription& description, size_t index,
                                    const std::vector<unsigned char>& transaction, size_t transaction_offset) {
    const std::vector<unsigned char> raw = EncodeWire(description);
    const std::vector<unsigned char> proof_wire = EncodeWire(description.zkproof);
    const std::vector<unsigned char> signature_wire = EncodeWire(description.spendAuthSig);
    if (raw.size() != 384) throw WireError("native Sapling spend serialization does not have fixed width");
    if (proof_wire.size() != 192) throw WireError("native Sapling spend proof does not have fixed width");
    if (signature_wire.size() != 64) throw WireError("native Sapling spend signature does not have fixed width");
    RequireSlice(raw, 0, EncodeWire(description.cv), "Sapling spend cv");
    RequireSlice(raw, 32, EncodeWire(description.anchor), "Sapling spend anchor");
    RequireSlice(raw, 64, EncodeWire(description.nullifier), "Sapling spend nullifier");
    RequireSlice(raw, 96, EncodeWire(description.rk), "Sapling spend rk");
    RequireSlice(raw, 128, proof_wire, "Sapling spend proof");
    RequireSlice(raw, 320, signature_wire, "Sapling spend authorization signature");
    RequireSlice(transaction, transaction_offset, raw, "V4 Sapling spend");
    UniValue out(UniValue::VOBJ);
    out.pushKV("index", Number(static_cast<uint64_t>(index)));
    out.pushKV("wireHex", Hex(raw));
    out.pushKV("wireSize", Number(static_cast<uint64_t>(raw.size())));
    out.pushKV("cv", HashField(description.cv));
    out.pushKV("anchor", HashField(description.anchor));
    out.pushKV("nullifier", HashField(description.nullifier));
    out.pushKV("rk", HashField(description.rk));
    out.pushKV("proof", BytesField(proof_wire));
    out.pushKV("spendAuthSig", BytesField(signature_wire));
    return out;
}
static UniValue ProjectSaplingOutput(const OutputDescription& description, size_t index,
                                     const std::vector<unsigned char>& transaction, size_t transaction_offset) {
    const std::vector<unsigned char> raw = EncodeWire(description);
    const std::vector<unsigned char> encrypted_wire = EncodeWire(description.encCiphertext);
    const std::vector<unsigned char> outgoing_wire = EncodeWire(description.outCiphertext);
    const std::vector<unsigned char> proof_wire = EncodeWire(description.zkproof);
    if (raw.size() != 948) throw WireError("native Sapling output serialization does not have fixed width");
    if (encrypted_wire.size() != 580) throw WireError("native Sapling encrypted ciphertext does not have fixed width");
    if (outgoing_wire.size() != 80) throw WireError("native Sapling outgoing ciphertext does not have fixed width");
    if (proof_wire.size() != 192) throw WireError("native Sapling output proof does not have fixed width");
    RequireSlice(raw, 0, EncodeWire(description.cv), "Sapling output cv");
    RequireSlice(raw, 32, EncodeWire(description.cm), "Sapling output cmu");
    RequireSlice(raw, 64, EncodeWire(description.ephemeralKey), "Sapling output ephemeralKey");
    RequireSlice(raw, 96, encrypted_wire, "Sapling output encrypted ciphertext");
    RequireSlice(raw, 676, outgoing_wire, "Sapling output outgoing ciphertext");
    RequireSlice(raw, 756, proof_wire, "Sapling output proof");
    RequireSlice(transaction, transaction_offset, raw, "V4 Sapling output");
    UniValue out(UniValue::VOBJ);
    out.pushKV("index", Number(static_cast<uint64_t>(index)));
    out.pushKV("wireHex", Hex(raw));
    out.pushKV("wireSize", Number(static_cast<uint64_t>(raw.size())));
    out.pushKV("cv", HashField(description.cv));
    out.pushKV("cmu", HashField(description.cm));
    out.pushKV("ephemeralKey", HashField(description.ephemeralKey));
    out.pushKV("encryptedCiphertext", BytesField(encrypted_wire));
    out.pushKV("outCiphertext", BytesField(outgoing_wire));
    out.pushKV("proof", BytesField(proof_wire));
    return out;
}
static size_t RequireCompactSize(const std::vector<unsigned char>& raw, size_t start, uint64_t expected, const char* label) {
    if (start == raw.size()) throw WireError(std::string("native serialized ") + label + " is truncated");
    const unsigned char tag = raw[start];
    size_t width = 1;
    uint64_t value = tag;
    if (tag == 253) {
        width = 3;
        if (raw.size() - start < width) throw WireError(std::string("native serialized ") + label + " is truncated");
        value = static_cast<uint64_t>(raw[start + 1]) | (static_cast<uint64_t>(raw[start + 2]) << 8);
        if (value < 253) throw WireError(std::string("native serialized ") + label + " is noncanonical");
    } else if (tag == 254) {
        width = 5;
        if (raw.size() - start < width) throw WireError(std::string("native serialized ") + label + " is truncated");
        value = static_cast<uint64_t>(raw[start + 1]) | (static_cast<uint64_t>(raw[start + 2]) << 8) |
            (static_cast<uint64_t>(raw[start + 3]) << 16) | (static_cast<uint64_t>(raw[start + 4]) << 24);
        if (value <= 0xffff) throw WireError(std::string("native serialized ") + label + " is noncanonical");
    } else if (tag == 255) {
        width = 9;
        if (raw.size() - start < width) throw WireError(std::string("native serialized ") + label + " is truncated");
        value = 0;
        for (size_t i = 0; i < 8; ++i) value |= static_cast<uint64_t>(raw[start + i + 1]) << (8 * i);
        if (value <= UINT32_MAX) throw WireError(std::string("native serialized ") + label + " is noncanonical");
    }
    if (value != expected) throw WireError(std::string("native serialized ") + label + " does not match native count");
    return width;
}
static bool IsSupportedRawSaplingV4(const CTransaction& tx) {
    return tx.fOverwintered && tx.nVersion == 4 && tx.nVersionGroupId == 0x892F2085;
}
static UniValue ProjectRawSaplingTransaction(const CTransaction& tx, size_t index) {
    if (!IsSupportedRawSaplingV4(tx)) throw WireError("raw Sapling observation requires V4");
    const std::vector<unsigned char> raw = Encode(tx);
    const uint32_t header = tx.GetHeader();
    const std::vector<unsigned char> version_wire = EncodeWire(header);
    const std::vector<unsigned char> group_wire = EncodeWire(tx.nVersionGroupId);
    const std::vector<unsigned char> inputs_wire = EncodeWire(tx.vin);
    const std::vector<unsigned char> outputs_wire = EncodeWire(tx.vout);
    const std::vector<unsigned char> lock_time_wire = EncodeWire(tx.nLockTime);
    const std::vector<unsigned char> expiry_wire = EncodeWire(tx.nExpiryHeight);
    const std::vector<unsigned char> balance_wire = EncodeWire(tx.valueBalance);
    CheckI64Wire(tx.valueBalance, balance_wire, "Sapling balance");
    size_t pos = 0;
    RequireSlice(raw, pos, version_wire, "V4 transaction version word"); pos += version_wire.size();
    RequireSlice(raw, pos, group_wire, "V4 group ID"); pos += group_wire.size();
    RequireSlice(raw, pos, inputs_wire, "V4 transparent inputs"); pos += inputs_wire.size();
    RequireSlice(raw, pos, outputs_wire, "V4 transparent outputs"); pos += outputs_wire.size();
    RequireSlice(raw, pos, lock_time_wire, "V4 lock time"); pos += lock_time_wire.size();
    RequireSlice(raw, pos, expiry_wire, "V4 expiry height"); pos += expiry_wire.size();
    RequireSlice(raw, pos, balance_wire, "V4 Sapling balance"); pos += balance_wire.size();
    pos += RequireCompactSize(raw, pos, static_cast<uint64_t>(tx.vShieldedSpend.size()), "V4 Sapling spend count");
    const size_t spends_start = pos;
    if (tx.vShieldedSpend.size() > (raw.size() - pos) / 384) throw WireError("native V4 Sapling spends have unexpected extent");
    pos += 384 * tx.vShieldedSpend.size();
    pos += RequireCompactSize(raw, pos, static_cast<uint64_t>(tx.vShieldedOutput.size()), "V4 Sapling output count");
    const size_t outputs_start = pos;
    if (tx.vShieldedOutput.size() > (raw.size() - pos) / 948) throw WireError("native V4 Sapling outputs have unexpected extent");
    pos += 948 * tx.vShieldedOutput.size();
    pos += RequireCompactSize(raw, pos, static_cast<uint64_t>(tx.vJoinSplit.size()), "V4 Groth16 JoinSplit count");
    const size_t joinsplits_start = pos;
    if (tx.vJoinSplit.size() > (raw.size() - pos) / 1698) throw WireError("native V4 Groth16 JoinSplits have unexpected extent");
    pos += 1698 * tx.vJoinSplit.size();
    UniValue authorization(UniValue::VOBJ);
    authorization.pushKV("present", UniValue(!tx.vJoinSplit.empty()));
    if (tx.vJoinSplit.empty()) {
        authorization.pushKV("publicKey", UniValue());
        authorization.pushKV("signatureWireHex", UniValue());
    } else {
        const std::vector<unsigned char> public_key_wire = EncodeWire(tx.joinSplitPubKey);
        const std::vector<unsigned char> signature_wire = EncodeWire(tx.joinSplitSig);
        if (public_key_wire.size() != 32 || signature_wire.size() != 64)
            throw WireError("native V4 JoinSplit authorization does not have fixed widths");
        RequireSlice(raw, pos, public_key_wire, "V4 JoinSplit public key"); pos += public_key_wire.size();
        RequireSlice(raw, pos, signature_wire, "V4 JoinSplit signature"); pos += signature_wire.size();
        authorization.pushKV("publicKey", HashField(tx.joinSplitPubKey));
        authorization.pushKV("signatureWireHex", Hex(signature_wire));
    }
    const bool binding_present = !tx.vShieldedSpend.empty() || !tx.vShieldedOutput.empty();
    UniValue binding_signature;
    if (binding_present) {
        const std::vector<unsigned char> binding_wire = EncodeWire(tx.bindingSig);
        if (binding_wire.size() != 64) throw WireError("native V4 Sapling binding signature does not have fixed width");
        RequireSlice(raw, pos, binding_wire, "V4 Sapling binding signature"); pos += binding_wire.size();
        binding_signature = UniValue(Hex(binding_wire));
    }
    if (pos != raw.size()) throw WireError("native V4 transaction serialization has unexpected trailing bytes");
    UniValue version(UniValue::VOBJ);
    version.pushKV("rawWord", Number(static_cast<uint64_t>(header)));
    version.pushKV("rawWordWireHex", Hex(version_wire));
    version.pushKV("unflaggedVersion", Number(static_cast<uint64_t>(tx.nVersion)));
    version.pushKV("overwintered", UniValue(tx.fOverwintered));
    UniValue serialized(UniValue::VOBJ);
    serialized.pushKV("rawHex", Hex(raw));
    serialized.pushKV("rawSize", Number(static_cast<uint64_t>(raw.size())));
    serialized.pushKV("transactionHashDisplay", tx.GetHash().GetHex());
    UniValue spends(UniValue::VARR);
    for (size_t i = 0; i < tx.vShieldedSpend.size(); ++i)
        spends.push_back(ProjectSaplingSpend(tx.vShieldedSpend[i], i, raw, spends_start + 384 * i));
    UniValue outputs(UniValue::VARR);
    for (size_t i = 0; i < tx.vShieldedOutput.size(); ++i)
        outputs.push_back(ProjectSaplingOutput(tx.vShieldedOutput[i], i, raw, outputs_start + 948 * i));
    UniValue joinsplits(UniValue::VARR);
    for (size_t i = 0; i < tx.vJoinSplit.size(); ++i)
        joinsplits.push_back(ProjectGroth16JoinSplit(tx.vJoinSplit[i], header, i, raw, joinsplits_start + 1698 * i));
    UniValue out(UniValue::VOBJ);
    out.pushKV("txIndex", Number(static_cast<uint64_t>(index)));
    out.pushKV("version", version);
    out.pushKV("groupId", UInt32Field(tx.nVersionGroupId, group_wire, "V4 group ID"));
    out.pushKV("expiryHeight", UInt32Field(tx.nExpiryHeight, expiry_wire, "V4 expiry height"));
    out.pushKV("lockTime", UInt32Field(tx.nLockTime, lock_time_wire, "V4 lock time"));
    out.pushKV("saplingBalance", Number(static_cast<int64_t>(tx.valueBalance)));
    out.pushKV("balanceBytes", Hex(balance_wire));
    out.pushKV("transparentInputsCount", Number(static_cast<uint64_t>(tx.vin.size())));
    out.pushKV("transparentOutputsCount", Number(static_cast<uint64_t>(tx.vout.size())));
    out.pushKV("spends", spends);
    out.pushKV("outputs", outputs);
    out.pushKV("joinSplits", joinsplits);
    out.pushKV("authorization", authorization);
    out.pushKV("bindingSig", binding_signature);
    out.pushKV("serialized", serialized);
    out.pushKV("rawSize", Number(static_cast<uint64_t>(raw.size())));
    return out;
}
static UniValue ProjectRawSaplingTransactions(const ParsedBlock& parsed) {
    UniValue out(UniValue::VARR);
    for (size_t i = 0; i < parsed.block.vtx.size(); ++i)
        if (IsSupportedRawSaplingV4(parsed.block.vtx[i]))
            out.push_back(ProjectRawSaplingTransaction(parsed.block.vtx[i], i));
    return out;
}
static bool IsSupportedRawSproutV3(const CTransaction& tx) {
    return tx.fOverwintered && tx.nVersion == 3 && tx.nVersionGroupId == 0x03C48270;
}
static UniValue ProjectRawSproutTransaction(const CTransaction& tx, size_t index) {
    const std::vector<unsigned char> raw = Encode(tx);
    const uint32_t header = tx.GetHeader();
    const auto version_wire = EncodeWire(header);
    RequireSlice(raw, 0, version_wire, "transaction version word");
    // The caller has already checked the supported flagged pair.
    const bool overwinter_v3 = tx.fOverwintered;
    std::vector<unsigned char> group_wire, expiry_wire;
    if (overwinter_v3) {
        group_wire = EncodeWire(tx.nVersionGroupId);
        RequireSlice(raw, 4, group_wire, "V3 group ID");
        const size_t lock_offset = 4 + group_wire.size()
            + ::GetSerializeSize(tx.vin, SER_NETWORK, PROTOCOL_VERSION)
            + ::GetSerializeSize(tx.vout, SER_NETWORK, PROTOCOL_VERSION);
        const std::vector<unsigned char> lock_time = EncodeWire(tx.nLockTime);
        RequireSlice(raw, lock_offset, lock_time, "V3 lock time");
        expiry_wire = EncodeWire(tx.nExpiryHeight);
        RequireSlice(raw, lock_offset + lock_time.size(), expiry_wire, "V3 expiry height");
    }
    UniValue version(UniValue::VOBJ);
    version.pushKV("rawWord", Number(static_cast<uint64_t>(header)));
    version.pushKV("rawWordWireHex", Hex(version_wire));
    version.pushKV("unflaggedVersion", Number(static_cast<uint64_t>(tx.nVersion)));
    version.pushKV("overwintered", UniValue(tx.fOverwintered));
    UniValue serialized(UniValue::VOBJ);
    serialized.pushKV("rawHex", Hex(raw));
    serialized.pushKV("rawSize", Number(static_cast<uint64_t>(raw.size())));
    serialized.pushKV("transactionHashDisplay", tx.GetHash().GetHex());
    UniValue joinsplits(UniValue::VARR);
    for (size_t i = 0; i < tx.vJoinSplit.size(); ++i) joinsplits.push_back(ProjectJoinSplit(tx.vJoinSplit[i], header, i));
    UniValue authorization(UniValue::VOBJ);
    authorization.pushKV("present", UniValue(!tx.vJoinSplit.empty()));
    if (tx.vJoinSplit.empty()) {
        authorization.pushKV("publicKey", UniValue());
        authorization.pushKV("signatureWireHex", UniValue());
    } else {
        authorization.pushKV("publicKey", HashField(tx.joinSplitPubKey));
        authorization.pushKV("signatureWireHex", HexStr(tx.joinSplitSig.begin(), tx.joinSplitSig.end()));
    }
    UniValue out(UniValue::VOBJ);
    out.pushKV("txIndex", Number(static_cast<uint64_t>(index)));
    out.pushKV("version", version);
    if (overwinter_v3) {
        out.pushKV("groupId", UInt32Field(tx.nVersionGroupId, group_wire, "V3 group ID"));
        out.pushKV("expiryHeight", UInt32Field(tx.nExpiryHeight, expiry_wire, "V3 expiry height"));
    }
    out.pushKV("nativeSerialized", serialized);
    out.pushKV("joinSplits", joinsplits);
    out.pushKV("authorization", authorization);
    return out;
}
static UniValue ProjectRawSproutTransactions(const ParsedBlock& parsed) {
    UniValue out(UniValue::VARR);
    for (size_t i = 0; i < parsed.block.vtx.size(); ++i) {
        const CTransaction& tx = parsed.block.vtx[i];
        if ((!tx.fOverwintered && tx.nVersion >= 2) || IsSupportedRawSproutV3(tx))
            out.push_back(ProjectRawSproutTransaction(tx, i));
    }
    return out;
}

static UniValue SignatureDigestAuthority(uint32_t version) {
    UniValue out(UniValue::VOBJ);
    out.pushKV("sourcePin", kSourcePin);
    out.pushKV("sourceLocator",
        "src/script/interpreter.cpp:SignatureHash; src/primitives/transaction.h:CTransaction::SerializationOp; "
        "src/serialize.h:Serialize(int32_t); src/amount.h:CAmount");
    if (version == 4)
        out.pushKV("signatureDigestVersion", Number(static_cast<uint64_t>(4)));
    return out;
}

static UniValue SignatureDigestBinding(const UniValue& context) {
    RequireKeys(context, {"transactionIndex", "branchId", "rawHashType", "target"});
    UniValue out(UniValue::VOBJ);
    out.pushKV("transactionIndex", Field(context, "transactionIndex"));
    out.pushKV("branchId", Field(context, "branchId"));
    out.pushKV("rawHashType", Field(context, "rawHashType"));
    out.pushKV("target", Field(context, "target"));
    return out;
}

static UniValue SignatureDigestRefused(UniValue out, const std::string& kind, const std::string& code) {
    out.pushKV("status", "refused");
    out.pushKV("kind", kind);
    out.pushKV("code", code);
    return out;
}

static uint64_t SignatureDigestNatural(const UniValue& value, const char* field, uint64_t maximum,
                                       const char* code) {
    try {
        return Natural(value, field, maximum);
    } catch (const std::exception&) {
        throw SignatureDigestRefusal("context", code);
    }
}

static int64_t SignatureDigestInteger(const UniValue& value, const char* field, const char* code) {
    try {
        return Integer(value, field);
    } catch (const std::exception&) {
        throw SignatureDigestRefusal("context", code);
    }
}

static std::vector<unsigned char> SignatureDigestScriptCode(const UniValue& target) {
    try {
        const std::string script = String(Field(target, "scriptCode"), "scriptCode");
        if (script.size() / 2 > kMaxSignatureDigestScript)
            throw SignatureDigestRefusal("resource", "script-code-limit");
        return HexBytes(Field(target, "scriptCode"), "scriptCode", kMaxSignatureDigestScript);
    } catch (const SignatureDigestRefusal&) {
        throw;
    } catch (const std::exception&) {
        throw SignatureDigestRefusal("context", "script-code");
    }
}

static UniValue ObserveSignatureDigest(const ParsedBlock& parsed, const UniValue& context,
                                       uint32_t version) {
    UniValue out(UniValue::VOBJ);
    try {
        out = SignatureDigestBinding(context);
    } catch (const std::exception&) {
        return SignatureDigestRefused(out, "context", "shape");
    }
    try {
        const uint64_t requested_transaction = SignatureDigestNatural(
            Field(context, "transactionIndex"), "transactionIndex",
            static_cast<uint64_t>(std::numeric_limits<size_t>::max()), "transaction-index");
        if (requested_transaction >= parsed.block.vtx.size())
            throw SignatureDigestRefusal("context", "transaction-index");
        const size_t transaction_index = static_cast<size_t>(requested_transaction);
        const CTransaction& tx = parsed.block.vtx[transaction_index];
        const uint32_t required_header = version == 4 ? kSaplingV4Header : kOverwinterV3Header;
        const uint32_t required_group = version == 4 ? kSaplingV4GroupId : kOverwinterV3GroupId;
        if (tx.GetHeader() != required_header)
            throw SignatureDigestRefusal("wire", "version");
        if (tx.nVersionGroupId != required_group)
            throw SignatureDigestRefusal("wire", "group-id");

        const std::vector<unsigned char> serialized = Encode(tx);
        if (version == 4) {
            if (transaction_index >= parsed.transaction_spans.size())
                throw SignatureDigestRefusal("source", "transaction-serialization");
            const auto& span = parsed.transaction_spans[transaction_index];
            const bool raw_serialization_match = serialized.size() == span.second - span.first &&
                std::equal(serialized.begin(), serialized.end(), parsed.raw.begin() + span.first);
            out.pushKV("serialized", BytesField(serialized));
            out.pushKV("rawSerializationMatch", UniValue(raw_serialization_match));
            if (!raw_serialization_match)
                throw SignatureDigestRefusal("source", "serialization-normalized");
        }

        const uint32_t branch_id = static_cast<uint32_t>(SignatureDigestNatural(
            Field(context, "branchId"), "branchId", UINT32_MAX, "branch-id"));
        const uint32_t raw_hash_type = static_cast<uint32_t>(SignatureDigestNatural(
            Field(context, "rawHashType"), "rawHashType", UINT32_MAX, "raw-hash-type"));

        const UniValue& target = Field(context, "target");
        if (!target.isObject()) throw SignatureDigestRefusal("context", "target");
        std::string target_kind;
        try {
            target_kind = String(Field(target, "kind"), "target.kind");
        } catch (const std::exception&) {
            throw SignatureDigestRefusal("context", "target");
        }

        unsigned int native_input = NOT_AN_INPUT;
        CScript script_code;
        CAmount amount = 0;
        if (target_kind == "none") {
            try {
                RequireKeys(target, {"kind"});
            } catch (const std::exception&) {
                throw SignatureDigestRefusal("context", "target");
            }
        } else if (target_kind == "transparent") {
            try {
                RequireKeys(target, {"kind", "index", "scriptCode", "amount"});
            } catch (const std::exception&) {
                throw SignatureDigestRefusal("context", "target");
            }
            const uint64_t input_index = SignatureDigestNatural(
                Field(target, "index"), "target.index", UINT64_MAX, "input-index");
            if (input_index >= static_cast<uint64_t>(UINT_MAX))
                throw SignatureDigestRefusal("context", "native-input-index");
            if (input_index >= tx.vin.size())
                throw SignatureDigestRefusal("context", "input-index");
            const std::vector<unsigned char> script = SignatureDigestScriptCode(target);
            script_code = CScript(script.begin(), script.end());
            amount = static_cast<CAmount>(
                SignatureDigestInteger(Field(target, "amount"), "target.amount", "amount"));
            native_input = static_cast<unsigned int>(input_index);
            if (native_input == NOT_AN_INPUT)
                throw SignatureDigestRefusal("context", "native-input-index");
        } else {
            throw SignatureDigestRefusal("context", "target");
        }

        uint256 digest;
        try {
            digest = SignatureHash(script_code, tx, native_input, NativeHashType(raw_hash_type),
                                   amount, branch_id);
        } catch (const SignatureDigestRefusal&) {
            throw;
        } catch (const std::exception&) {
            throw SignatureDigestRefusal("wire", "native-signature-hash");
        }
        const std::vector<unsigned char> raw_digest = EncodeWire(digest);
        if (raw_digest.size() != 32)
            throw SignatureDigestRefusal("wire", "native-digest-width");
        out.pushKV("status", "ok");
        if (version == 3)
            out.pushKV("serialized", BytesField(serialized));
        out.pushKV("digest", Hex(raw_digest));
        return out;
    } catch (const SignatureDigestRefusal& refusal) {
        return SignatureDigestRefused(out, refusal.kind, refusal.code);
    } catch (const std::exception&) {
        return SignatureDigestRefused(out, "context", "invalid");
    }
}

static UniValue ProjectBlock(const ParsedBlock& parsed) { UniValue out(UniValue::VOBJ); out.pushKV("rawSha256", parsed.raw_sha256); out.pushKV("hash", parsed.block.GetHash().GetHex()); out.pushKV("parentHash", parsed.block.hashPrevBlock.GetHex()); out.pushKV("version", Number(static_cast<int64_t>(parsed.block.nVersion))); out.pushKV("time", Number(static_cast<uint64_t>(parsed.block.nTime))); out.pushKV("nBits", Number(static_cast<uint64_t>(parsed.block.nBits))); out.pushKV("merkleRoot", parsed.block.hashMerkleRoot.GetHex()); out.pushKV("commitment", parsed.block.hashFinalSaplingRoot.GetHex()); out.pushKV("rawSize", Number(static_cast<uint64_t>(parsed.raw.size()))); UniValue txs(UniValue::VARR); for (const CTransaction& tx : parsed.block.vtx) txs.push_back(ProjectTx(tx)); out.pushKV("transactions", txs); return out; }
static UniValue ProjectTransactionMerkle(const ParsedBlock& parsed) {
    bool mutated = false;
    const uint256 computed_root = parsed.block.BuildMerkleTree(&mutated);
    bool duplicate_ids = false;
    std::set<uint256> seen_ids;
    UniValue transactions(UniValue::VARR);
    for (size_t i = 0; i < parsed.block.vtx.size(); ++i) {
        const CTransaction& transaction = parsed.block.vtx[i];
        const uint256 id = transaction.GetHash();
        if (!seen_ids.insert(id).second) duplicate_ids = true;
        UniValue item(UniValue::VOBJ);
        item.pushKV("index", Number(static_cast<uint64_t>(i)));
        item.pushKV("serialized", BytesField(Encode(transaction)));
        item.pushKV("id", HashField(id));
        transactions.push_back(item);
    }
    UniValue out(UniValue::VOBJ);
    out.pushKV("sourcePin", kSourcePin);
    out.pushKV("sourceLocator", "src/primitives/block.cpp:CBlock::BuildMerkleTree");
    out.pushKV("transactionHashLocator", "src/primitives/transaction.cpp:CTransaction::UpdateHash");
    out.pushKV("transactionHashSerializerLocator", "src/hash.h:SerializeHash");
    out.pushKV("transactions", transactions);
    out.pushKV("claimedRoot", HashField(parsed.block.hashMerkleRoot));
    out.pushKV("computedRoot", HashField(computed_root));
    out.pushKV("matchesClaimedRoot", UniValue(computed_root == parsed.block.hashMerkleRoot));
    out.pushKV("mutated", UniValue(mutated));
    out.pushKV("duplicateIds", UniValue(duplicate_ids));
    out.pushKV("duplicateIdsDefinition", "any repeated transaction GetHash() value");
    return out;
}

static void CheckFrontier(const std::vector<unsigned char>& raw) { size_t pos = 0; const auto option = [&]() { if (pos == raw.size() || raw[pos] > 1) throw WireError("invalid Sprout frontier option"); const unsigned char tag = raw[pos++]; if (tag && raw.size() - pos < 32) throw WireError("truncated Sprout frontier"); if (tag) pos += 32; }; option(); option(); if (pos == raw.size()) throw WireError("truncated Sprout parent count"); const unsigned char count = raw[pos++]; if (count >= INCREMENTAL_MERKLE_TREE_DEPTH) throw WireError("Sprout parent count outside depth"); for (unsigned char i = 0; i < count; ++i) option(); if (pos != raw.size()) throw WireError("trailing Sprout frontier"); }
static SproutMerkleTree ReadSprout(const std::string& hex) { UniValue value(hex); std::vector<unsigned char> raw = HexBytes(value, "sproutFrontier", 4096, false); CheckFrontier(raw); CDataStream stream(raw, SER_NETWORK, PROTOCOL_VERSION); SproutMerkleTree tree; stream >> tree; if (!stream.empty() || Encode(tree) != raw) throw WireError("noncanonical Sprout frontier"); return tree; }

class PrimitiveBridge {
public:
    PrimitiveBridge(const Profile& profile, Parameters& parameters, bool compare_signatures = false)
        : profile(profile), parameters(parameters), cached(false), compare_signatures(compare_signatures) {}
    UniValue Hello() const {
        const ParsedBlock genesis = ParseBlock(parameters.genesis());
        SproutMerkleTree sprout;
        UniValue out = Reply("ok");
        out.pushKV("profileId", profile.id); out.pushKV("profileSha256", profile.sha256); out.pushKV("sourcePin", kSourcePin);
        UniValue caps(UniValue::VOBJ);
        caps.pushKV("phgr", UniValue(true)); caps.pushKV("sproutGroth16", UniValue(false)); caps.pushKV("sapling", UniValue(false));
        caps.pushKV("history", UniValue(false)); caps.pushKV("sproutAnchorTrace", UniValue(true));
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
        out.pushKV("sourceSemantics", "zcashd-2.0.7 strict full early oracle and PHGR provider");
        caps.pushKV("fullOracle", UniValue(true));
        SaplingMerkleTree sapling;
        out.pushKV("emptySaplingRoot", sapling.root().GetHex()); out.pushKV("emptySaplingFrontier", Hex(Encode(sapling)));
#else
        out.pushKV("sourceSemantics", "zcashd-2.0.7 pre-Sapling primitives only; strict PHGR, no full oracle");
        caps.pushKV("fullOracle", UniValue(false));
        // No Sapling operations are performed in this build. Echo the unused
        // genesis Sapling fields of the bound profile for the common handshake.
        out.pushKV("emptySaplingRoot", Field(profile.Genesis(), "emptySaplingRoot"));
        out.pushKV("emptySaplingFrontier", Field(profile.Genesis(), "emptySaplingFrontier"));
#endif
        out.pushKV("capabilities", caps); out.pushKV("genesis", ProjectBlock(genesis)); out.pushKV("genesisRaw", Hex(genesis.raw));
        out.pushKV("emptySproutRoot", sprout.root().GetHex()); out.pushKV("emptySproutFrontier", Hex(Encode(sprout)));
        return out;
    }
    UniValue Project(const UniValue& request) {
        cached = false;
        const bool project_header = request.exists("projectHeader");
        const bool project_sprout_raw = request.exists("projectSproutRaw");
        const bool project_sapling_raw = request.exists("projectSaplingRaw");
        const bool observe_transaction_merkle = request.exists("observeTransactionMerkle");
        const bool signature_digest_contexts = request.exists("signatureDigestContexts");
        const bool signature_digest_version = request.exists("signatureDigestVersion");
        std::set<std::string> expected = {"command", "rawBlock", "schemaVersion"};
        if (project_header) expected.insert("projectHeader");
        if (project_sprout_raw) expected.insert("projectSproutRaw");
        if (project_sapling_raw) expected.insert("projectSaplingRaw");
        if (observe_transaction_merkle) expected.insert("observeTransactionMerkle");
        if (signature_digest_contexts) expected.insert("signatureDigestContexts");
        if (signature_digest_version) expected.insert("signatureDigestVersion");
        RequireKeys(request, expected);
        const bool include_header = project_header && Bool(Field(request, "projectHeader"), "projectHeader");
        const bool include_sprout_raw = project_sprout_raw && Bool(Field(request, "projectSproutRaw"), "projectSproutRaw");
        const bool include_sapling_raw = project_sapling_raw && Bool(Field(request, "projectSaplingRaw"), "projectSaplingRaw");
        const bool include_transaction_merkle = observe_transaction_merkle &&
            Bool(Field(request, "observeTransactionMerkle"), "observeTransactionMerkle");
        if (signature_digest_contexts &&
            (!Field(request, "signatureDigestContexts").isArray() ||
             Field(request, "signatureDigestContexts").size() > kMaxSignatureDigestContexts))
            throw WireError("signatureDigestContexts must be a bounded array");
        if (signature_digest_version && !signature_digest_contexts)
            throw WireError("signatureDigestVersion requires signatureDigestContexts");
        uint32_t digest_version = 3;
        if (signature_digest_version) {
            const uint64_t requested_version =
                Natural(Field(request, "signatureDigestVersion"), "signatureDigestVersion", 4);
            if (requested_version != 4)
                throw WireError("signatureDigestVersion must be 4");
            digest_version = 4;
        }
        // V3 retains the historic exact block-reader contract. For an explicitly
        // requested V4 observation, retain the source bytes long enough to report
        // a typed transaction-serialization normalization instead of hashing it.
        current = ParseBlock(Field(request, "rawBlock"), digest_version != 4);
        cached = digest_version != 4;
        UniValue out = Reply("ok");
        out.pushKV("block", ProjectBlock(current));
        if (include_header) out.pushKV("header", ProjectHeader(current));
        if (include_sprout_raw) out.pushKV("rawSproutTransactions", ProjectRawSproutTransactions(current));
        if (include_sapling_raw) out.pushKV("rawSaplingTransactions", ProjectRawSaplingTransactions(current));
        if (include_transaction_merkle) out.pushKV("transactionMerkle", ProjectTransactionMerkle(current));
        if (signature_digest_contexts) {
            UniValue observations(UniValue::VARR);
            const UniValue& contexts = Field(request, "signatureDigestContexts");
            for (size_t i = 0; i < contexts.size(); ++i)
                observations.push_back(ObserveSignatureDigest(current, contexts[i], digest_version));
            out.pushKV("signatureDigestAuthority", SignatureDigestAuthority(digest_version));
            out.pushKV("signatureDigests", observations);
        }
        return out;
    }
    UniValue Execute(const UniValue& request) {
        RequireKeys(request, {"command", "jobs", "schemaVersion"});
        if (!cached) throw WireError("execute requires immediately preceding project");
        const UniValue& jobs = Field(request, "jobs");
        if (!jobs.isArray() || jobs.size() > 4096) throw WireError("jobs must be bounded");
        UniValue receipts(UniValue::VARR);
        for (size_t i = 0; i < jobs.size(); ++i) {
            const uint64_t height = Natural(Field(jobs[i], "height"), "height", INT32_MAX);
            if (AtOrAfter(profile, height, "nu5"))
                throw WireError("legacy zcashd primitives stop before NU5");
#ifdef ZPOON_LEGACY_PRIMITIVES_ONLY
            if (AtOrAfter(profile, height, "sapling"))
                throw WireError("verifier-only legacy primitives stop before Sapling");
#endif
            UniValue receipt = One(jobs[i]); const bool ok = receipt["ok"].get_bool();
            receipts.push_back(receipt); if (!ok) break;
        }
        UniValue out = Reply("ok"); out.pushKV("receipts", receipts); return out;
    }
private:
    const Profile& profile; Parameters& parameters; ParsedBlock current; bool cached; const bool compare_signatures;
#include "legacy_script_job.hpp"
    const CTransaction& Bind(const UniValue& job, uint64_t& kind, uint64_t& height, uint64_t& txi, uint64_t& jsi) const { RequireKeys(job, {"blockHash", "height", "history", "joinSplitIndex", "kind", "parentHash", "previousOutputs", "profileSha256", "rawSha256", "saplingFrontier", "sproutAnchorTrees", "sproutFrontier", "txIndex"}); kind = Natural(Field(job, "kind"), "kind", 10); height = Natural(Field(job, "height"), "height", UINT32_MAX); txi = Natural(Field(job, "txIndex"), "txIndex", current.block.vtx.size()); jsi = Natural(Field(job, "joinSplitIndex"), "joinSplitIndex", UINT32_MAX); if (Hash32(Field(job, "blockHash"), "blockHash") != current.block.GetHash() || Hash32(Field(job, "parentHash"), "parentHash") != current.block.hashPrevBlock || String(Field(job, "rawSha256"), "rawSha256") != current.raw_sha256 || String(Field(job, "profileSha256"), "profileSha256") != profile.sha256) throw WireError("job does not bind profile/raw block"); if (txi >= current.block.vtx.size()) throw WireError("job txIndex out of range"); if (!Field(job, "previousOutputs").isArray() || !Field(job, "sproutAnchorTrees").isArray()) throw WireError("job arrays required"); return current.block.vtx[txi]; }
    UniValue One(const UniValue& job) const {
        uint64_t kind, height, txi, jsi;
        const CTransaction& tx = Bind(job, kind, height, txi, jsi);
        if (kind == 0) {
            if (txi || jsi) throw WireError("header transaction context");
            if (!CheckEquihashSolution(&current.block, parameters.consensus())) return Receipt(job, false, "equihash");
            if (!CheckProofOfWork(current.block.GetHash(), current.block.nBits, parameters.consensus())) return Receipt(job, false, "proof_of_work");
            bool mutated = false;
            const uint256 root = current.block.BuildMerkleTree(&mutated);
            uint64_t sigops = 0;
            for (const CTransaction& item : current.block.vtx) sigops += GetLegacySigOpCount(item);
            return Receipt(job, root == current.block.hashMerkleRoot && !mutated, root == current.block.hashMerkleRoot ? (mutated ? "mutated" : "ok") : "merkle", sigops, root.GetHex(), mutated);
        }
        if (kind == 1) {
            return LegacyScriptJob(job, tx, height, parameters.consensus());
        }
        if (kind == 2) return JoinSplitSignature(job, tx, height, jsi);
        if (kind == 3) return JoinSplitPhgr(job, tx, height, jsi);
        if (kind == 4) { SproutMerkleTree tree = ReadSprout(String(Field(job, "sproutFrontier"), "sproutFrontier")); for (const CTransaction& item : current.block.vtx) for (const JSDescription& js : item.vJoinSplit) for (const uint256& cm : js.commitments) tree.append(cm); return Receipt(job, true, "ok", 0, "", false, tree.root().GetHex(), Hex(Encode(tree))); }
        if (kind == 8) return AnchorTrace(job, txi, jsi);
        return Receipt(job, false, kind == 5 ? "unsupported_sprout_groth16" : "unsupported_era_job");
    }
    static unsigned int SproutFormat(const CTransaction& tx) {
        if (!tx.fOverwintered && tx.nVersion >= 2) return 2;
        if (tx.GetHeader() == kOverwinterV3Header && tx.nVersionGroupId == kOverwinterV3GroupId) return 3;
        if (tx.GetHeader() == kSaplingV4Header && tx.nVersionGroupId == kSaplingV4GroupId) return 4;
        throw WireError("unsupported JoinSplit transaction format");
    }
    static void CheckJoinSplitContext(const UniValue& job) {
        if (!Field(job, "previousOutputs").empty() || !Field(job, "sproutAnchorTrees").empty() ||
            !Field(job, "history").isNull() || !String(Field(job, "sproutFrontier"), "sproutFrontier").empty() ||
            !String(Field(job, "saplingFrontier"), "saplingFrontier").empty())
            throw WireError("JoinSplit job has foreign context");
    }
    UniValue JoinSplitSignature(const UniValue& job, const CTransaction& tx, uint64_t height, uint64_t index) const {
        CheckJoinSplitContext(job);
        if (index || tx.vJoinSplit.empty()) throw WireError("JoinSplit signature target absent");
        if (AtOrAfter(profile, height, "canopy")) throw WireError("legacy Ed25519 stops before Canopy");
        const auto format = SproutFormat(tx);
        const uint32_t branch = CurrentEpochBranchId(static_cast<int>(height), parameters.consensus());
        const uint256 hash = SignatureHash(CScript(), tx, NOT_AN_INPUT, SIGHASH_ALL, 0, branch);
        const auto* signature = tx.joinSplitSig.data();
        const auto* public_key = tx.joinSplitPubKey.begin();
        const auto* message = hash.begin();
        const bool ok = crypto_sign_verify_detached(signature, message, hash.size(), public_key) == 0;
        UniValue out = Receipt(job, ok, ok ? "ok" : "joinsplit_signature");
        if (ok || compare_signatures) {
            UniValue observation(UniValue::VOBJ);
            observation.pushKV("source", "sprout-signature-v1");
            observation.pushKV("format", Number(format));
            observation.pushKV("branchId", Number(branch));
            observation.pushKV("revision", "pre-canopy");
            observation.pushKV("publicKey", HexStr(public_key, tx.joinSplitPubKey.end()));
            observation.pushKV("signature", HexStr(signature, signature + tx.joinSplitSig.size()));
            observation.pushKV("sighash", HexStr(message, hash.end()));
            out.pushKV("sproutSignature", observation);
        }
        return out;
    }
    UniValue JoinSplitPhgr(const UniValue& job, const CTransaction& tx, uint64_t height, uint64_t index) const {
        CheckJoinSplitContext(job);
        if (index >= tx.vJoinSplit.size()) throw WireError("JoinSplit index out of range");
        const auto format = SproutFormat(tx);
        const auto& js = tx.vJoinSplit[index];
        const auto* proof = boost::get<libzcash::PHGRProof>(&js.proof);
        if (format == 4 || !proof || AtOrAfter(profile, height, "sapling"))
            throw WireError("PHGR job outside its historical proof domain");
        PhgrObservation observation;
        ObservePhgrCall capture(observation);
        auto verifier = libzcash::ProofVerifier::Strict();
        const bool ok = parameters.verify(js, verifier, tx.joinSplitPubKey);
        UniValue out = Receipt(job, ok, ok ? "ok" : "phgr", 0, "", false, "", "", 1);
        if (ok) {
            if (!observation.captured_input) throw WireError("PHGR verification omitted its consumed input observation");
            observation.fields.pushKV("source", "sprout-proof-v1");
            observation.fields.pushKV("format", Number(format));
            observation.fields.pushKV("branchId", Number(CurrentEpochBranchId(static_cast<int>(height), parameters.consensus())));
            observation.fields.pushKV("revision", "phgr");
            observation.fields.pushKV("keySha256", kPhgrKeySha256);
            observation.fields.pushKV("proof", Hex(EncodeWire(*proof)));
            out.pushKV("sproutProof", observation.fields);
        }
        return out;
    }
    UniValue AnchorTrace(const UniValue& job, uint64_t tx_index, uint64_t js_index) const {
        if (tx_index || js_index || !Field(job, "previousOutputs").empty() || !Field(job, "history").isNull() ||
            !String(Field(job, "saplingFrontier"), "saplingFrontier").empty())
            throw WireError("Sprout anchor trace has foreign context");
        (void)ReadSprout(String(Field(job, "sproutFrontier"), "sproutFrontier"));
        std::map<uint256, SproutMerkleTree> trees;
        const UniValue& anchors = Field(job, "sproutAnchorTrees");
        for (size_t i = 0; i < anchors.size(); ++i) {
            RequireKeys(anchors[i], {"frontier", "root"});
            auto tree = ReadSprout(String(Field(anchors[i], "frontier"), "anchor.frontier"));
            const auto root = Hash32(Field(anchors[i], "root"), "anchor.root");
            if (tree.root() != root || !trees.emplace(root, std::move(tree)).second)
                throw WireError("invalid or duplicate Sprout anchor tree");
        }
        UniValue trace(UniValue::VARR);
        for (size_t txi = 0; txi < current.block.vtx.size(); ++txi) {
            // coins.cpp:HaveJoinSplitRequirements: this map is transaction-local;
            // look here before the parent view, and keep the first equal root.
            std::map<uint256, SproutMerkleTree> intermediates;
            const auto& descriptions = current.block.vtx[txi].vJoinSplit;
            for (size_t j = 0; j < descriptions.size(); ++j) {
                const auto& js = descriptions[j];
                const SproutMerkleTree* selected;
                const auto intermediate = intermediates.find(js.anchor);
                if (intermediate != intermediates.end()) {
                    selected = &intermediate->second;
                } else {
                    const auto historical = trees.find(js.anchor);
                    if (historical == trees.end()) return Receipt(job, false, "sprout_anchor");
                    selected = &historical->second;
                }
                auto next = *selected;
                for (const auto& commitment : js.commitments) next.append(commitment);
                const auto output_root = next.root();
                UniValue item(UniValue::VOBJ);
                item.pushKV("txIndex", Number(static_cast<uint64_t>(txi)));
                item.pushKV("joinSplitIndex", Number(static_cast<uint64_t>(j)));
                item.pushKV("inputRoot", js.anchor.GetHex());
                item.pushKV("inputFrontier", Hex(Encode(*selected)));
                item.pushKV("outputRoot", output_root.GetHex());
                item.pushKV("outputFrontier", Hex(Encode(next)));
                trace.push_back(item);
                intermediates.emplace(output_root, std::move(next));
            }
        }
        return Receipt(job, true, "ok", 0, "", false, "", "", 0, &trace);
    }
};

#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
class OracleState {
public:
    OracleState(const Profile& profile, Parameters& parameters, const std::string& state_dir) : profile(profile), parameters(parameters), coins(NULL), live(false), raw_dir(boost::filesystem::path(state_dir) / "raw") {
        const boost::filesystem::path path(state_dir);
        if (boost::filesystem::exists(path) && !boost::filesystem::is_empty(path)) throw WireError("state directory must be fresh");
        boost::filesystem::create_directories(raw_dir);
        mapArgs["-datadir"] = path.string(); mapArgs["-checkpoints"] = "0"; mapArgs["-txindex"] = "0";
        ClearDatadirCache(); SetupEnvironment(); fCheckpointsEnabled = false; fCheckBlockIndex = false;
        try {
            boost::filesystem::create_directories(GetDataDir() / "blocks"); pblocktree = new CBlockTreeDB(1 << 20, false, true);
            coins = new CCoinsViewDB(1 << 23, false, true); pcoinsTip = new CCoinsViewCache(coins);
            if (!InitBlockIndex(parameters.chainparams())) throw WireError("source genesis initialization failed");
            Remember(ParseBlock(parameters.chainparams().GenesisBlock()), 0); live = true;
        } catch (...) { Cleanup(); throw; }
    }
    ~OracleState() { Cleanup(); }
    UniValue Hello() const { PrimitiveBridge bridge(profile, parameters); return bridge.Hello(); }
    UniValue Validate(const UniValue& request) {
        RequireKeys(request, {"command", "commit", "rawBlock", "schemaVersion"});
        ParsedBlock parsed = ParseBlock(Field(request, "rawBlock")); const bool commit = Bool(Field(request, "commit"), "commit");
        CValidationState state; UniValue records(UniValue::VARR); CAmount transparent_delta = 0;
        {
            LOCK(cs_main);
            if (chainActive.Tip() == NULL || parsed.block.hashPrevBlock != chainActive.Tip()->GetBlockHash()) return Outcome("operational", "parent-not-active-tip", "oracle-precondition", records);
            if (AtOrAfter(profile, static_cast<uint64_t>(chainActive.Height()) + 1, "nu5"))
                return Outcome("operational", "unsupported-nu5", "oracle-capability", records);
            const bool header = CheckBlockHeader(parsed.block, state, parameters.chainparams(), true);
            Record(records, "CheckBlockHeader", header, state); if (!header) return Finish(state, "CheckBlockHeader", records);
            state = CValidationState();
            const bool tested = TestBlockValidity(state, parameters.chainparams(), parsed.block, chainActive.Tip(), true, true);
            Record(records, "TestBlockValidity", tested, state); if (!tested) return Finish(state, "TestBlockValidity", records);
            if (commit) transparent_delta = SourceTracker::TransparentDelta(parsed.block, chainActive.Height() + 1);
        }
        if (!commit) return Outcome("accepted", "valid", "TestBlockValidity", records);
        state = CValidationState();
        const bool processed = ProcessNewBlock(state, parameters.chainparams(), NULL, &parsed.block, true, NULL);
        Record(records, "ProcessNewBlock", processed, state); if (!processed || !state.IsValid()) return Finish(state, "ProcessNewBlock", records);
        Remember(parsed, transparent_delta);
        UniValue out = Outcome("accepted", "accepted", "ProcessNewBlock", records);
        out.pushKV("blockHash", parsed.block.GetHash().GetHex()); out.pushKV("height", Number(chainActive.Height())); return out;
    }
    void EmitSnapshot() const {
        LOCK(cs_main);
        const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
        std::string era = "sprout";
        for (const std::pair<const char*, Consensus::UpgradeIndex>& item : std::vector<std::pair<const char*, Consensus::UpgradeIndex> >{{"overwinter", Consensus::UPGRADE_OVERWINTER}, {"sapling", Consensus::UPGRADE_SAPLING}, {"blossom", Consensus::UPGRADE_BLOSSOM}})
            if (consensus.NetworkUpgradeActive(chainActive.Height(), item.second)) era = item.first;
        tracker.Emit(profile, era, UniValue(), UniValue(UniValue::VARR));
    }
private:
    const Profile& profile; Parameters& parameters; CCoinsViewDB* coins; bool live;
    boost::filesystem::path raw_dir;
    SourceTracker tracker;
    void Remember(const ParsedBlock& parsed, CAmount delta) {
        char filename[32]; std::snprintf(filename, sizeof(filename), "%010llu.raw", static_cast<unsigned long long>(chainActive.Height()));
        WriteFile(raw_dir / filename, parsed.raw); tracker.Remember(parsed.block, parsed.raw_sha256, delta);
    }
    static UniValue Outcome(const std::string& outcome, const std::string& code, const std::string& stage, const UniValue& records) { UniValue out = Reply(outcome); out.pushKV("code", code); out.pushKV("stage", stage); out.pushKV("records", records); return out; }
    static void Record(UniValue& records, const std::string& call, bool ok, const CValidationState& state) { UniValue item(UniValue::VOBJ); item.pushKV("call", call); item.pushKV("ok", UniValue(ok)); item.pushKV("rejectCode", Number(static_cast<uint64_t>(state.GetRejectCode()))); item.pushKV("reason", state.GetRejectReason().empty() ? (ok ? "valid" : "source-error") : state.GetRejectReason()); records.push_back(item); }
    static UniValue Finish(const CValidationState& state, const std::string& stage, const UniValue& records) { return Outcome(state.IsInvalid() ? "rejected" : "operational", state.GetRejectReason().empty() ? "source-operational-failure" : state.GetRejectReason(), stage, records); }
    void Cleanup() { if (!live && pcoinsTip == NULL && pblocktree == NULL) return; UnloadBlockIndex(); delete pcoinsTip; pcoinsTip = NULL; delete coins; coins = NULL; delete pblocktree; pblocktree = NULL; live = false; }
};
#endif
static void ServePrimitives(const Profile& profile, Parameters& parameters, bool compare_signatures) {
 PrimitiveBridge bridge(profile, parameters, compare_signatures); bool closed = false; std::string line; for (BoundedLine input; !closed && (input = ReadBoundedLine(line)).got;) { UniValue response; try { if (input.too_long || !input.terminated || (!line.empty() && line.back() == '\r')) throw WireError("invalid bounded LF frame"); UniValue request; if (!request.read(line) || !request.isObject()) throw WireError("invalid JSON"); RequireSchema(request); const std::string command = String(Field(request, "command"), "command"); if (command == "hello") { RequireKeys(request, {"command", "schemaVersion"}); response = bridge.Hello(); } else if (command == "project") response = bridge.Project(request); else if (command == "execute") response = bridge.Execute(request); else if (command == "close") { RequireKeys(request, {"command", "schemaVersion"}); response = Reply("closed"); closed = true; } else throw WireError("unsupported primitive command"); } catch (const std::exception& error) { response = Operational(error.what()); } std::cout << response.write() << "\n" << std::flush; } }

#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
static void ServeOracle(const Profile& profile, Parameters& parameters, const std::string& dir) {
    OracleState state(profile, parameters, dir); bool closed = false; std::string line;
    for (BoundedLine input; !closed && (input = ReadBoundedLine(line)).got;) {
        UniValue response;
        try {
            if (input.too_long || !input.terminated || (!line.empty() && line.back() == '\r')) throw WireError("invalid bounded LF frame");
            UniValue request; if (!request.read(line) || !request.isObject()) throw WireError("invalid JSON");
            RequireSchema(request); const std::string command = String(Field(request, "command"), "command");
            if (command == "snapshot") { RequireKeys(request, {"command", "schemaVersion"}); state.EmitSnapshot(); continue; }
            if (command == "hello") { RequireKeys(request, {"command", "schemaVersion"}); response = state.Hello(); }
            else if (command == "validate") response = state.Validate(request);
            else if (command == "close") { RequireKeys(request, {"command", "schemaVersion"}); response = Reply("closed"); closed = true; }
            else throw WireError("unsupported oracle command");
        } catch (const std::exception& error) { response = Operational(error.what()); }
        std::cout << response.write() << "\n" << std::flush;
    }
}
#endif
static void Usage() {
#ifdef ZPOON_LEGACY_PRIMITIVES_ONLY
    std::cerr << "historical-era-legacy primitives|describe --profile FILE --params DIR\n";
#else
    std::cerr << "historical-era-legacy primitives|compare-signatures|oracle|describe --profile FILE --params DIR [--state-dir FRESH]\n"
              << "historical-era-legacy generate --profile FILE --params DIR --output CORPUS --height N --seed N\n";
#endif
}
} // namespace
using namespace historical_eras;
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
#include "generator_legacy.hpp"
#endif

int main(int argc, char** argv) {
    try {
        if (argc < 2) { Usage(); return 2; }
        const std::string mode(argv[1]);
        std::map<std::string, std::string> options;
        const std::set<std::string> allowed = {"--profile", "--params", "--state-dir", "--output", "--height", "--seed"};
        for (int i = 2; i < argc; i += 2) {
            const std::string key(argv[i]);
            if (!allowed.count(key) || i + 1 == argc || !options.emplace(key, argv[i + 1]).second) throw WireError("invalid or duplicate option");
        }
#ifdef ZPOON_LEGACY_PRIMITIVES_ONLY
        const bool compare_signatures = false;
#else
        const bool compare_signatures = mode == "compare-signatures";
#endif
        std::set<std::string> expected = {"--profile", "--params"};
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
        if (mode == "oracle") expected.insert("--state-dir");
        else if (mode == "generate") { expected.insert("--output"); expected.insert("--height"); expected.insert("--seed"); }
        else
#endif
        if (mode != "primitives" && !compare_signatures && mode != "describe") throw WireError("unknown mode");
        if (options.size() != expected.size()) throw WireError("mode option set mismatch");
        for (const std::string& key : expected) if (!options.count(key) || options.at(key).empty()) throw WireError("missing mode option");
        Profile profile = Profile::Load(options.at("--profile")); Parameters parameters(profile, options.at("--params"));
        if (mode == "primitives" || compare_signatures) ServePrimitives(profile, parameters, compare_signatures);
        else if (mode == "describe") { PrimitiveBridge bridge(profile, parameters); std::cout << bridge.Hello().write() << "\n"; }
#ifndef ZPOON_LEGACY_PRIMITIVES_ONLY
        else if (mode == "oracle") ServeOracle(profile, parameters, options.at("--state-dir"));
        else {
            if (profile.Mainnet()) throw WireError("public Mainnet history must be captured, not fixture-mined");
            UniValue height, seed;
            if (!height.setNumStr(options.at("--height")) || !seed.setNumStr(options.at("--seed"))) throw WireError("invalid generation number");
            GenerateLegacy(profile, parameters, options.at("--output"), static_cast<uint32_t>(Natural(height, "height", UINT32_MAX)), Natural(seed, "seed", UINT64_MAX));
        }
#endif
        return 0;
    } catch (const std::exception& error) { std::cerr << "historical-era-legacy: " << error.what() << "\n"; return 1; }
}
