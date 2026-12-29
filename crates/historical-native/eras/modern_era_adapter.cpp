// Full-era source adapter for zcashd 4.1.1. It deliberately uses the pinned
// node's parser, consensus branches, proof APIs, and ProcessNewBlock path.
#include "adapter_common.hpp"

#include <map>
#include <set>

#include <boost/optional.hpp>
#include <sodium.h>

#include "arith_uint256.h"
#include "chain.h"
#include "chainparams.h"
#include "coins.h"
#include "consensus/validation.h"
#include "crypto/equihash.h"
#include "hash.h"
#include "key.h"
#include "main.h"
#include "noui.h"
#include "pow.h"
#include "proof_verifier.h"
#include "script/interpreter.h"
#include "streams.h"
#include "txdb.h"
#include "util.h"
#include "zcash/IncrementalMerkleTree.hpp"
#include "zcash/JoinSplit.hpp"
#include "zcash/History.hpp"
#include "zcash/Note.hpp"
#include "librustzcash.h"
#include "key_io.h"
#include "consensus/funding.h"
#include "transaction_projection.hpp"
#include "modern_joinsplit.hpp"
#include "oracle_tracking.hpp"
#include "equihash_mining.hpp"

namespace {
using namespace historical_eras;
static const char* const kSourcePin = "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d";

struct ParsedBlock { CBlock block; std::vector<unsigned char> raw; std::string raw_sha256; };
static std::vector<unsigned char> Encode(const CBlock& block) { CDataStream data(SER_NETWORK, PROTOCOL_VERSION); data << block; return std::vector<unsigned char>(data.begin(), data.end()); }
static std::vector<unsigned char> Encode(const SproutMerkleTree& tree) { CDataStream data(SER_NETWORK, PROTOCOL_VERSION); data << tree; return std::vector<unsigned char>(data.begin(), data.end()); }
static std::vector<unsigned char> Encode(const SaplingMerkleTree& tree) { CDataStream data(SER_NETWORK, PROTOCOL_VERSION); data << tree; return std::vector<unsigned char>(data.begin(), data.end()); }
static ParsedBlock ParseBlock(const UniValue& raw) {
    ParsedBlock parsed; parsed.raw = HexBytes(raw, "rawBlock", kMaxRawBlock, false);
    try { CDataStream data(parsed.raw, SER_NETWORK, PROTOCOL_VERSION); data >> parsed.block; if (!data.empty() || Encode(parsed.block) != parsed.raw) throw WireError("rawBlock did not round-trip exactly"); }
    catch (const WireError&) { throw; } catch (const std::exception& e) { throw WireError(std::string("rawBlock parse failed: ") + e.what()); }
    parsed.raw_sha256 = Sha256(parsed.raw); return parsed;
}
static ParsedBlock ParseBlock(const CBlock& block) { ParsedBlock parsed; parsed.block = block; parsed.raw = Encode(block); parsed.raw_sha256 = Sha256(parsed.raw); return parsed; }

// Original LeafToEntry writes only its tag and node; its final child-slot bytes
// are uninitialized. Canonical wire padding is zero, never source process memory.
static std::string HistoryEntryHex(const HistoryEntry& entry) {
    if (entry.bytes[0] != 0 && entry.bytes[0] != 1) throw WireError("unknown source history entry tag");
    HistoryEntry canonical = {};
    const size_t used = entry.bytes[0] == 1 ? 1 + NODE_SERIALIZED_LENGTH : ENTRY_SERIALIZED_LENGTH;
    std::copy(entry.bytes, entry.bytes + used, canonical.bytes);
    return HexStr(canonical.bytes, canonical.bytes + ENTRY_SERIALIZED_LENGTH);
}
static uint256 Hash32(const UniValue& value, const char* label) { const std::string hex = String(value, label); if (!LowerHex(hex, 32)) throw WireError(std::string(label) + " must be Hash32"); return uint256S(hex); }

// These methods form legal protected-base-member pointers. They are used against
// the selected CChainParams base object; the selected object is never downcast.
class ChainParamsAccess : public CChainParams {
public:
    static Consensus::Params CChainParams::* ConsensusSlot() { return &ChainParamsAccess::consensus; }
    static CBlock CChainParams::* GenesisSlot() { return &ChainParamsAccess::genesis; }
    static CMessageHeader::MessageStartChars CChainParams::* MagicSlot() { return &ChainParamsAccess::pchMessageStart; }
    static CBaseKeyConstants CChainParams::* KeysSlot() { return &ChainParamsAccess::keyConstants; }
    static std::vector<std::string> CChainParams::* FoundersSlot() { return &ChainParamsAccess::vFoundersRewardAddress; }
    static std::string CChainParams::* CurrencySlot() { return &ChainParamsAccess::strCurrencyUnits; }
    static uint32_t CChainParams::* CoinTypeSlot() { return &ChainParamsAccess::bip44CoinType; }
    static CCheckpointData CChainParams::* CheckpointsSlot() { return &ChainParamsAccess::checkpointData; }
    static CAmount CChainParams::* SproutCheckpointHeightSlot() { return &ChainParamsAccess::nSproutValuePoolCheckpointHeight; }
    static CAmount CChainParams::* SproutCheckpointBalanceSlot() { return &ChainParamsAccess::nSproutValuePoolCheckpointBalance; }
    static uint256 CChainParams::* SproutCheckpointHashSlot() { return &ChainParamsAccess::hashSproutValuePoolCheckpointBlock; }
    static bool CChainParams::* Zip209Slot() { return &ChainParamsAccess::fZIP209Enabled; }
};

#include "source_projection.hpp"

static int Activation(const UniValue& activations, const char* name) { const UniValue& value = Field(activations, name); return value.isNull() ? Consensus::NetworkUpgrade::NO_ACTIVATION_HEIGHT : static_cast<int>(Natural(value, name, INT32_MAX)); }
static bool OutsideEra(const Profile& profile, uint64_t height) {
    const UniValue& nu5 = Field(profile.Activations(), "nu5");
    return !nu5.isNull() && height >= Natural(nu5, "nu5", UINT32_MAX);
}
static void CheckNetworkProjection(const Profile& profile, const CChainParams& params) {
    UniValue magic_value(String(Field(profile.document["network"], "magic"), "network.magic"));
    const std::vector<unsigned char> expected = HexBytes(magic_value, "network.magic", 4, false);
    if (!std::equal(expected.begin(), expected.end(), params.MessageStart())) throw WireError("profile network magic does not match selected source network");
    const UniValue& founders = Field(profile.Subsidy(), "founders");
    const std::vector<std::string>& source_founders = params.*ChainParamsAccess::FoundersSlot();
    if (founders.size() != source_founders.size()) throw WireError("profile founders table does not match selected source network");
    for (size_t i = 0; i < founders.size(); ++i) if (String(Field(founders[i], "address"), "founder.address") != source_founders[i]) throw WireError("profile founders address does not match selected source network");
}
static void CheckGenesisProjection(const Profile& profile, const CChainParams& params) {
    const ParsedBlock source = ParseBlock(params.GenesisBlock());
    const UniValue& genesis = profile.Genesis();
    if (source.block.GetHash().GetHex() != String(Field(genesis, "blockHash"), "genesis.blockHash") ||
        source.raw_sha256 != String(Field(genesis, "rawSha256"), "genesis.rawSha256") ||
        Hex(source.raw) != String(Field(genesis, "rawHex"), "genesis.rawHex"))
        throw WireError("profile genesis does not match selected source genesis");
    SproutMerkleTree sprout; SaplingMerkleTree sapling;
    if (sprout.root().GetHex() != String(Field(genesis, "emptySproutRoot"), "genesis.emptySproutRoot") || Hex(Encode(sprout)) != String(Field(genesis, "emptySproutFrontier"), "genesis.emptySproutFrontier") ||
        sapling.root().GetHex() != String(Field(genesis, "emptySaplingRoot"), "genesis.emptySaplingRoot") || Hex(Encode(sapling)) != String(Field(genesis, "emptySaplingFrontier"), "genesis.emptySaplingFrontier"))
        throw WireError("profile empty tree projection disagrees with source");
    CheckNetworkProjection(profile, params);
    if (!SameProjection(ProfileSourceProjection(profile), SourceConsensusProjection(params)))
        throw WireError("profile pre-NU5 projection disagrees with effective source parameters");
}
static void Configure(const Profile& profile) {
    if (profile.Mainnet()) {
        SelectParams(CBaseChainParams::MAIN);
        if (profile.address_network != "mainnet") throw WireError("mainnet profile address network mismatch");
        CheckGenesisProjection(profile, Params());
        return; // Mainnet is selected unchanged: no mutable fields are touched.
    }
    SelectParams(CBaseChainParams::REGTEST);
    CChainParams& target = Params(CBaseChainParams::REGTEST);
    if (profile.address_network != "testnet" && profile.address_network != "mainnet")
        throw WireError("configured profile has unsupported address network");
    const CChainParams& addresses = Params(profile.address_network == "testnet" ? CBaseChainParams::TESTNET : CBaseChainParams::MAIN);
    target.*ChainParamsAccess::KeysSlot() = addresses.*ChainParamsAccess::KeysSlot();
    target.*ChainParamsAccess::CurrencySlot() = addresses.*ChainParamsAccess::CurrencySlot();
    target.*ChainParamsAccess::CoinTypeSlot() = addresses.*ChainParamsAccess::CoinTypeSlot();
    target.*ChainParamsAccess::GenesisSlot() = ParseBlock(Field(profile.Genesis(), "rawHex")).block;
    UniValue magic_value(String(Field(Field(profile.document, "network"), "magic"), "network.magic"));
    const std::vector<unsigned char> magic = HexBytes(magic_value, "network.magic", 4, false);
    std::copy(magic.begin(), magic.end(), target.*ChainParamsAccess::MagicSlot());
    target.*ChainParamsAccess::CheckpointsSlot() = CCheckpointData();
    Consensus::Params& consensus = target.*ChainParamsAccess::ConsensusSlot();
    const UniValue& pow = profile.Pow(); const UniValue& subsidy = profile.Subsidy(); const UniValue& activations = profile.Activations();
    consensus.nEquihashN = static_cast<unsigned int>(Natural(Field(pow, "equihashN"), "pow.equihashN", UINT32_MAX));
    consensus.nEquihashK = static_cast<unsigned int>(Natural(Field(pow, "equihashK"), "pow.equihashK", UINT32_MAX));
    consensus.powLimit = uint256S(String(Field(pow, "powLimit"), "pow.powLimit"));
    consensus.nPowAveragingWindow = static_cast<int64_t>(Natural(Field(pow, "averagingWindow"), "pow.averagingWindow", INT64_MAX));
    consensus.nPowMaxAdjustUp = static_cast<int64_t>(Natural(Field(pow, "maxAdjustUp"), "pow.maxAdjustUp", INT64_MAX));
    consensus.nPowMaxAdjustDown = static_cast<int64_t>(Natural(Field(pow, "maxAdjustDown"), "pow.maxAdjustDown", INT64_MAX));
    consensus.nPreBlossomPowTargetSpacing = static_cast<int64_t>(Natural(Field(pow, "preBlossomSpacing"), "pow.preBlossomSpacing", INT64_MAX));
    consensus.nPostBlossomPowTargetSpacing = static_cast<int64_t>(Natural(Field(pow, "postBlossomSpacing"), "pow.postBlossomSpacing", INT64_MAX));
    const UniValue& min_difficulty = Field(pow, "minDifficultyAfterParentHeight");
    consensus.nPowAllowMinDifficultyBlocksAfterHeight = min_difficulty.isNull() ? boost::none : boost::optional<uint32_t>(static_cast<uint32_t>(Natural(min_difficulty, "pow.minDifficultyAfterParentHeight", UINT32_MAX)));
    if (Bool(Field(pow, "noRetargeting"), "pow.noRetargeting")) throw WireError("4.1.1 has no profile-addressable noRetargeting source field");
    consensus.nSubsidySlowStartInterval = static_cast<int>(Natural(Field(subsidy, "slowStartInterval"), "subsidy.slowStartInterval", INT32_MAX));
    consensus.nPreBlossomSubsidyHalvingInterval = static_cast<int>(Natural(Field(subsidy, "preBlossomHalvingInterval"), "subsidy.preBlossomHalvingInterval", INT32_MAX));
    consensus.nPostBlossomSubsidyHalvingInterval = static_cast<int>(Natural(Field(subsidy, "postBlossomHalvingInterval"), "subsidy.postBlossomHalvingInterval", INT32_MAX));
    consensus.fCoinbaseMustBeShielded = Bool(Field(subsidy, "coinbaseMustBeShielded"), "subsidy.coinbaseMustBeShielded");
    consensus.nFundingPeriodLength = static_cast<int>(Natural(Field(subsidy, "fundingPeriodLength"), "subsidy.fundingPeriodLength", INT32_MAX));
    std::vector<std::string> founders;
    const UniValue& configured_founders = Field(subsidy, "founders");
    for (size_t i = 0; i < configured_founders.size(); ++i) founders.push_back(String(Field(configured_founders[i], "address"), "founder.address"));
    target.*ChainParamsAccess::FoundersSlot() = founders;
    consensus.vUpgrades[Consensus::UPGRADE_OVERWINTER].nActivationHeight = Activation(activations, "overwinter");
    consensus.vUpgrades[Consensus::UPGRADE_SAPLING].nActivationHeight = Activation(activations, "sapling");
    consensus.vUpgrades[Consensus::UPGRADE_BLOSSOM].nActivationHeight = Activation(activations, "blossom");
    consensus.vUpgrades[Consensus::UPGRADE_HEARTWOOD].nActivationHeight = Activation(activations, "heartwood");
    consensus.vUpgrades[Consensus::UPGRADE_CANOPY].nActivationHeight = Activation(activations, "canopy");
    for (uint32_t id = 0; id < Consensus::MAX_FUNDING_STREAMS; ++id) consensus.vFundingStreams[id] = boost::none;
    const UniValue& streams = Field(subsidy, "fundingStreams");
    for (size_t i = 0; i < streams.size(); ++i) {
        const UniValue& stream = streams[i];
        if (!InSourceVerificationInterval(profile, stream)) continue;
        const uint32_t id = static_cast<uint32_t>(Natural(Field(stream, "id"), "funding.id", Consensus::MAX_FUNDING_STREAMS - 1));
        std::vector<std::string> recipients;
        const UniValue& configured_recipients = Field(stream, "recipients");
        for (size_t j = 0; j < configured_recipients.size(); ++j) {
            if (String(Field(configured_recipients[j], "kind"), "funding.recipient.kind") == "deferred")
                throw WireError("deferred funding stream is outside this SDK's verification interval");
            recipients.push_back(String(Field(configured_recipients[j], "encoded"), "funding.recipient.encoded"));
        }
        consensus.AddZIP207FundingStream(target.*ChainParamsAccess::KeysSlot(), static_cast<Consensus::FundingStreamIndex>(id),
            static_cast<int>(Natural(Field(stream, "startHeight"), "funding.startHeight", INT32_MAX)),
            static_cast<int>(Natural(Field(stream, "endHeight"), "funding.endHeight", INT32_MAX)), recipients);
    }
    const UniValue& exceptions = profile.Exceptions();
    const UniValue& mtp_height = Field(exceptions, "mtpFutureFirstHeight");
    consensus.nFutureTimestampSoftForkHeight = mtp_height.isNull() ? INT32_MAX : static_cast<int>(Natural(mtp_height, "exceptions.mtpFutureFirstHeight", INT32_MAX));
    target.*ChainParamsAccess::Zip209Slot() = Bool(Field(exceptions, "zip209Enabled"), "exceptions.zip209Enabled");
    const UniValue& sprout_checkpoint = Field(exceptions, "sproutBalanceCheckpoint");
    if (sprout_checkpoint.isNull()) {
        target.*ChainParamsAccess::SproutCheckpointHeightSlot() = 0;
        target.*ChainParamsAccess::SproutCheckpointBalanceSlot() = 0;
        target.*ChainParamsAccess::SproutCheckpointHashSlot() = uint256();
    } else {
        target.*ChainParamsAccess::SproutCheckpointHeightSlot() = static_cast<CAmount>(Natural(Field(sprout_checkpoint, "height"), "checkpoint.height", INT32_MAX));
        target.*ChainParamsAccess::SproutCheckpointBalanceSlot() = static_cast<CAmount>(Integer(Field(sprout_checkpoint, "value"), "checkpoint.value"));
        target.*ChainParamsAccess::SproutCheckpointHashSlot() = uint256S(String(Field(sprout_checkpoint, "blockHash"), "checkpoint.blockHash"));
    }
    consensus.hashGenesisBlock = target.GenesisBlock().GetHash();
    consensus.nMinimumChainWork.SetNull();
    CheckGenesisProjection(profile, target);
}

class Parameters {
public:
    Parameters(const Profile& profile, const std::string& params) : active(false) {
        Configure(profile);
        if (init_and_check_sodium() == -1) throw WireError("libsodium initialization failed");
        ECC_Start();
        try {
            const boost::filesystem::path dir(params);
            // The profile also binds PHGR parameters for other actors, but
            // 4.1.1 cannot load or verify PHGR proofs.
            const auto spend = profile.ParameterPath(dir, "sapling-spend.params");
            const auto output = profile.ParameterPath(dir, "sapling-output.params");
            const auto sprout = profile.ParameterPath(dir, "sprout-groth16.params");
            sprout_vk = SproutVerificationKey(sprout);
            const auto a = spend.native(), b = output.native(), c = sprout.native();
            librustzcash_init_zksnark_params(reinterpret_cast<const codeunit*>(a.c_str()), a.size(), reinterpret_cast<const codeunit*>(b.c_str()), b.size(), reinterpret_cast<const codeunit*>(c.c_str()), c.size());
            active = true;
        } catch (...) { ECC_Stop(); throw; }
    }
    ~Parameters() { if (active) ECC_Stop(); }
    const CChainParams& chainparams() const { return Params(); }
    const std::string& SproutKey() const { return sprout_vk; }
private:
    std::string sprout_vk;
    bool active;
    ECCVerifyHandle verify_handle;
};

static UniValue ProjectBlock(const ParsedBlock& parsed) {
    const CBlock& block = parsed.block;
    UniValue out(UniValue::VOBJ);
    out.pushKV("rawSha256", parsed.raw_sha256); out.pushKV("hash", block.GetHash().GetHex());
    out.pushKV("parentHash", block.hashPrevBlock.GetHex()); out.pushKV("version", Number(static_cast<int64_t>(block.nVersion)));
    out.pushKV("time", Number(static_cast<uint64_t>(block.nTime))); out.pushKV("nBits", Number(static_cast<uint64_t>(block.nBits)));
    out.pushKV("merkleRoot", block.hashMerkleRoot.GetHex()); out.pushKV("commitment", block.hashLightClientRoot.GetHex());
    out.pushKV("rawSize", Number(static_cast<uint64_t>(parsed.raw.size())));
    UniValue txs(UniValue::VARR);
    for (const CTransaction& tx : block.vtx) txs.push_back(ProjectTx(tx));
    out.pushKV("transactions", txs);
    return out;
}

static size_t ReadCompact(const std::vector<unsigned char>& bytes, size_t& pos) {
    if (pos == bytes.size()) throw WireError("truncated CompactSize"); const unsigned char first = bytes[pos++];
    if (first < 253) return first; const size_t width = first == 253 ? 2 : first == 254 ? 4 : 8; if (bytes.size() - pos < width) throw WireError("truncated CompactSize"); uint64_t value = 0; for (size_t i = 0; i < width; ++i) value |= uint64_t(bytes[pos++]) << (8 * i); if ((first == 253 && value < 253) || (first == 254 && value <= 0xffff) || (first == 255 && value <= 0xffffffffULL) || value > SIZE_MAX) throw WireError("non-canonical CompactSize"); return static_cast<size_t>(value);
}
template <size_t Depth> static void CheckFrontier(const std::vector<unsigned char>& bytes) {
    size_t pos = 0; const auto option = [&]() { if (pos == bytes.size() || bytes[pos] > 1) throw WireError("invalid frontier option"); const unsigned char tag = bytes[pos++]; if (tag && bytes.size() - pos < 32) throw WireError("truncated frontier node"); if (tag) pos += 32; }; option(); option(); const size_t parents = ReadCompact(bytes, pos); if (parents >= Depth) throw WireError("frontier parent count exceeds depth"); for (size_t i = 0; i < parents; ++i) option(); if (pos != bytes.size()) throw WireError("trailing frontier bytes");
}
static SproutMerkleTree ReadSprout(const std::string& text) { const UniValue value(text); const std::vector<unsigned char> raw = HexBytes(value, "sproutFrontier", 4096, false); CheckFrontier<INCREMENTAL_MERKLE_TREE_DEPTH>(raw); CDataStream data(raw, SER_NETWORK, PROTOCOL_VERSION); SproutMerkleTree tree; data >> tree; if (!data.empty() || Encode(tree) != raw) throw WireError("noncanonical Sprout frontier"); return tree; }
static SaplingMerkleTree ReadSapling(const std::string& text) { const UniValue value(text); const std::vector<unsigned char> raw = HexBytes(value, "saplingFrontier", 4096, false); CheckFrontier<SAPLING_INCREMENTAL_MERKLE_TREE_DEPTH>(raw); CDataStream data(raw, SER_NETWORK, PROTOCOL_VERSION); SaplingMerkleTree tree; data >> tree; if (!data.empty() || Encode(tree) != raw) throw WireError("noncanonical Sapling frontier"); return tree; }

class PrimitiveBridge {
public:
    PrimitiveBridge(const Profile& profile, Parameters& parameters, bool compare_signatures = false)
        : profile(profile), parameters(parameters), cached(false), compare_signatures(compare_signatures) {}
    UniValue Hello() const {
        const ParsedBlock genesis = ParseBlock(parameters.chainparams().GenesisBlock());
        SproutMerkleTree sprout; SaplingMerkleTree sapling;
        UniValue reply = Reply("ok");
        reply.pushKV("profileId", profile.id); reply.pushKV("profileSha256", profile.sha256); reply.pushKV("sourcePin", kSourcePin);
        reply.pushKV("sourceSemantics", "zcashd-4.1.1 strict parser, ZIP-215 from Canopy, Groth16/Sapling/full oracle; PHGR unavailable");
        UniValue caps(UniValue::VOBJ);
        caps.pushKV("phgr", UniValue(false)); caps.pushKV("sproutGroth16", UniValue(true)); caps.pushKV("sapling", UniValue(true));
        caps.pushKV("history", UniValue(true)); caps.pushKV("fullOracle", UniValue(true));
        caps.pushKV("sproutInputObservations", UniValue(true));
        // Direct librustzcash calls are not a BatchValidator observation.
        caps.pushKV("saplingV4BatchObservations", UniValue(false));
        reply.pushKV("capabilities", caps); reply.pushKV("genesis", ProjectBlock(genesis)); reply.pushKV("genesisRaw", Hex(genesis.raw));
        reply.pushKV("emptySproutRoot", sprout.root().GetHex()); reply.pushKV("emptySproutFrontier", Hex(Encode(sprout)));
        reply.pushKV("emptySaplingRoot", sapling.root().GetHex()); reply.pushKV("emptySaplingFrontier", Hex(Encode(sapling)));
        return reply;
    }
    UniValue Project(const UniValue& request) {
        RequireKeys(request, {"command", "rawBlock", "schemaVersion"});
        current = ParseBlock(Field(request, "rawBlock")); cached = true;
        UniValue reply = Reply("ok"); reply.pushKV("block", ProjectBlock(current)); return reply;
    }
    UniValue Execute(const UniValue& request) {
        RequireKeys(request, {"command", "jobs", "schemaVersion"});
        if (!cached) throw WireError("execute requires immediately preceding project");
        const UniValue& jobs = Field(request, "jobs");
        if (!jobs.isArray() || jobs.size() > 4096) throw WireError("jobs must be bounded array");
        UniValue receipts(UniValue::VARR);
        for (size_t i = 0; i < jobs.size(); ++i) {
            UniValue receipt = ExecuteOne(jobs[i]); receipts.push_back(receipt); if (!receipt["ok"].get_bool()) break;
        }
        UniValue reply = Reply("ok"); reply.pushKV("receipts", receipts); return reply;
    }
private:
    const Profile& profile; Parameters& parameters; ParsedBlock current; bool cached; const bool compare_signatures;
    UniValue Receipt(const UniValue& job, bool ok, const std::string& code, uint64_t sigops = 0, const std::string& merkle = "", bool mutated = false, const std::string& sprout_root = "", const std::string& sprout_frontier = "", const std::string& sapling_root = "", const std::string& sapling_frontier = "", uint64_t proofs = 0, uint64_t spend_signatures = 0, uint64_t binding_signatures = 0, const UniValue* anchor_trace = NULL, const UniValue* history = NULL, const UniValue* recovered = NULL) const {
        UniValue out(UniValue::VOBJ); out.pushKV("job", job); out.pushKV("ok", UniValue(ok)); out.pushKV("code", code);
        out.pushKV("sigops", Number(sigops)); out.pushKV("merkleRoot", merkle); out.pushKV("mutated", UniValue(mutated));
        out.pushKV("sproutRoot", sprout_root); out.pushKV("sproutFrontier", sprout_frontier); out.pushKV("saplingRoot", sapling_root); out.pushKV("saplingFrontier", sapling_frontier);
        out.pushKV("anchorTrace", anchor_trace == NULL ? UniValue(UniValue::VARR) : *anchor_trace); out.pushKV("history", history == NULL ? UniValue() : *history);
        out.pushKV("recoveredOutputs", recovered == NULL ? UniValue(UniValue::VARR) : *recovered);
        out.pushKV("proofs", Number(proofs)); out.pushKV("spendSignatures", Number(spend_signatures)); out.pushKV("bindingSignatures", Number(binding_signatures)); return out;
    }
    const CTransaction& Bind(const UniValue& job, uint64_t& kind, uint64_t& height, uint64_t& tx_index, uint64_t& joinsplit_index) const {
        RequireKeys(job, {"blockHash", "height", "history", "joinSplitIndex", "kind", "parentHash", "previousOutputs", "profileSha256", "rawSha256", "saplingFrontier", "sproutAnchorTrees", "sproutFrontier", "txIndex"});
        kind = Natural(Field(job, "kind"), "kind", 10); height = Natural(Field(job, "height"), "height", UINT32_MAX); tx_index = Natural(Field(job, "txIndex"), "txIndex", current.block.vtx.size()); joinsplit_index = Natural(Field(job, "joinSplitIndex"), "joinSplitIndex", UINT32_MAX);
        if (OutsideEra(profile, height)) throw WireError("historical zcashd primitives stop at NU5");
        if (Hash32(Field(job, "blockHash"), "blockHash") != current.block.GetHash() || Hash32(Field(job, "parentHash"), "parentHash") != current.block.hashPrevBlock || String(Field(job, "rawSha256"), "rawSha256") != current.raw_sha256 || String(Field(job, "profileSha256"), "profileSha256") != profile.sha256) throw WireError("job does not bind to projected profile/raw block");
        if (tx_index >= current.block.vtx.size()) throw WireError("job txIndex out of range"); if (!Field(job, "previousOutputs").isArray() || !Field(job, "sproutAnchorTrees").isArray()) throw WireError("job context arrays required"); if (!Field(job, "history").isNull() && !Field(job, "history").isObject()) throw WireError("history must be null or object"); return current.block.vtx[tx_index];
    }
    UniValue ExecuteOne(const UniValue& job) const {
        uint64_t kind, height, tx_index, js_index; const CTransaction& tx = Bind(job, kind, height, tx_index, js_index);
        if (kind == 0) return Header(job, tx_index, js_index);
        if (kind == 1) return Scripts(job, tx, height, js_index);
        if (kind == 2) return JoinSplitSignature(job, tx, height, js_index);
        if (kind == 3) return Receipt(job, false, "unsupported_phgr");
        if (kind == 4) return SproutAppend(job);
        if (kind == 5) return SproutGroth(job, tx, height, js_index);
        if (kind == 6) return Sapling(job, tx, height);
        if (kind == 7) return SaplingAppend(job);
        if (kind == 8) return AnchorTrace(job);
        if (kind == 9) return HistoryAppend(job, height);
        if (kind == 10) return CoinbaseRecovery(job, height);
        throw WireError("unknown primitive job kind");
    }
    UniValue Header(const UniValue& job, uint64_t tx_index, uint64_t js_index) const { if (tx_index || js_index || Field(job, "previousOutputs").size() || !String(Field(job, "sproutFrontier"), "sproutFrontier").empty() || !String(Field(job, "saplingFrontier"), "saplingFrontier").empty()) throw WireError("header has foreign context"); if (!CheckEquihashSolution(&current.block, parameters.chainparams().GetConsensus())) return Receipt(job, false, "equihash"); if (!CheckProofOfWork(current.block.GetHash(), current.block.nBits, parameters.chainparams().GetConsensus())) return Receipt(job, false, "proof_of_work"); bool mutated = false; const uint256 root = current.block.BuildMerkleTree(&mutated); uint64_t sigops = 0; for (const CTransaction& item : current.block.vtx) sigops += GetLegacySigOpCount(item); if (root != current.block.hashMerkleRoot) return Receipt(job, false, "merkle", sigops, root.GetHex(), mutated); return Receipt(job, !mutated, mutated ? "mutated" : "ok", sigops, root.GetHex(), mutated); }
    UniValue Scripts(const UniValue& job, const CTransaction& tx, uint64_t height, uint64_t js_index) const { if (js_index || !String(Field(job, "sproutFrontier"), "sproutFrontier").empty() || !String(Field(job, "saplingFrontier"), "saplingFrontier").empty()) throw WireError("script job contains shielded context"); const UniValue& previous = Field(job, "previousOutputs"); if (tx.IsCoinBase()) return Receipt(job, previous.empty(), previous.empty() ? "ok" : "foreign_previous_outputs"); if (previous.size() != tx.vin.size()) throw WireError("previousOutputs must bind every transparent input"); PrecomputedTransactionData txdata(tx); uint64_t sigops = 0; const uint32_t branch = CurrentEpochBranchId(static_cast<int>(height), parameters.chainparams().GetConsensus()); for (size_t i = 0; i < tx.vin.size(); ++i) { const UniValue& prev = previous[i]; RequireKeys(prev, {"scriptPubKey", "value"}); const int64_t amount = Integer(Field(prev, "value"), "previousOutputs.value"); if (amount < 0 || amount > MAX_MONEY) throw WireError("previous output amount out of range"); const std::vector<unsigned char> bytes = HexBytes(Field(prev, "scriptPubKey"), "previousOutputs.scriptPubKey", 100000); CScript script(bytes.begin(), bytes.end()); ScriptError error = SCRIPT_ERR_OK; if (!VerifyScript(tx.vin[i].scriptSig, script, SCRIPT_VERIFY_P2SH | SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY, TransactionSignatureChecker(&tx, i, amount, txdata), branch, &error)) return Receipt(job, false, "script", sigops); if (script.IsPayToScriptHash()) sigops += script.GetSigOpCount(tx.vin[i].scriptSig); } return Receipt(job, true, "ok", sigops); }
    static void CheckJoinSplitContext(const UniValue& job) {
        if (!Field(job, "previousOutputs").empty() || !Field(job, "sproutAnchorTrees").empty() ||
            !Field(job, "history").isNull() || !String(Field(job, "sproutFrontier"), "sproutFrontier").empty() ||
            !String(Field(job, "saplingFrontier"), "saplingFrontier").empty())
            throw WireError("JoinSplit job has foreign context");
    }
    UniValue JoinSplitSignature(const UniValue& job, const CTransaction& tx, uint64_t height, uint64_t js_index) const {
        CheckJoinSplitContext(job);
        if (js_index || tx.vJoinSplit.empty()) throw WireError("expected one transaction-level JoinSplit signature");
        const auto& consensus = parameters.chainparams().GetConsensus();
        const auto branch = CurrentEpochBranchId(static_cast<int>(height), consensus);
        const auto digest = SignatureHash(CScript(), tx, NOT_AN_INPUT, SIGHASH_ALL, 0, branch);
        const bool canopy = consensus.NetworkUpgradeActive(static_cast<int>(height), Consensus::UPGRADE_CANOPY);
        UniValue call;
        const bool ok = VerifyJoinSplitSignature(tx, digest, branch, canopy, compare_signatures, call);
        UniValue result = Receipt(job, ok, ok ? "ok" : "joinsplit_signature");
        if (ok || compare_signatures) result.pushKV("sproutSignature", call);
        return result;
    }
    UniValue SproutGroth(const UniValue& job, const CTransaction& tx, uint64_t height, uint64_t index) const {
        CheckJoinSplitContext(job);
        if (index >= tx.vJoinSplit.size()) throw WireError("JoinSplit index out of range");
        if (!tx.fOverwintered || tx.nVersion != SAPLING_TX_VERSION || tx.nVersionGroupId != SAPLING_VERSION_GROUP_ID)
            throw WireError("Sprout Groth16 requires a V4 transaction");
        const auto branch = CurrentEpochBranchId(static_cast<int>(height), parameters.chainparams().GetConsensus());
        UniValue call;
        const bool ok = VerifySproutGroth16(tx.vJoinSplit[index], tx.joinSplitPubKey, branch, parameters.SproutKey(), call);
        UniValue result = Receipt(job, ok, ok ? "ok" : "sprout_groth16", 0, "", false, "", "", "", "", 1);
        if (ok) result.pushKV("sproutProof", call);
        return result;
    }
    UniValue Sapling(const UniValue& job, const CTransaction& tx, uint64_t height) const { if (!Field(job, "previousOutputs").empty() || !String(Field(job, "sproutFrontier"), "sproutFrontier").empty()) throw WireError("Sapling job has foreign context"); if (!parameters.chainparams().GetConsensus().NetworkUpgradeActive(static_cast<int>(height), Consensus::UPGRADE_SAPLING)) return Receipt(job, false, "sapling_inactive"); if (tx.vShieldedSpend.empty() && tx.vShieldedOutput.empty()) throw WireError("Sapling job targets a transaction without a bundle"); CScript empty; const uint256 sighash = SignatureHash(empty, tx, NOT_AN_INPUT, SIGHASH_ALL, 0, CurrentEpochBranchId(static_cast<int>(height), parameters.chainparams().GetConsensus())); void* ctx = librustzcash_sapling_verification_ctx_init(); if (!ctx) throw WireError("could not allocate Sapling verifier"); bool ok = true; for (const SpendDescription& spend : tx.vShieldedSpend) if (!librustzcash_sapling_check_spend(ctx, spend.cv.begin(), spend.anchor.begin(), spend.nullifier.begin(), spend.rk.begin(), spend.zkproof.begin(), spend.spendAuthSig.begin(), sighash.begin())) { ok = false; break; } if (ok) for (const OutputDescription& output : tx.vShieldedOutput) if (!librustzcash_sapling_check_output(ctx, output.cv.begin(), output.cmu.begin(), output.ephemeralKey.begin(), output.zkproof.begin())) { ok = false; break; } if (ok) ok = librustzcash_sapling_final_check(ctx, tx.valueBalance, tx.bindingSig.begin(), sighash.begin()); librustzcash_sapling_verification_ctx_free(ctx); return Receipt(job, ok, ok ? "ok" : "sapling", 0, "", false, "", "", "", "", static_cast<uint64_t>(tx.vShieldedSpend.size() + tx.vShieldedOutput.size()), static_cast<uint64_t>(tx.vShieldedSpend.size()), 1); }
    UniValue SproutAppend(const UniValue& job) const { if (!Field(job, "previousOutputs").empty()) throw WireError("Sprout append has previous output context"); SproutMerkleTree tree = ReadSprout(String(Field(job, "sproutFrontier"), "sproutFrontier")); for (const CTransaction& tx : current.block.vtx) for (const JSDescription& js : tx.vJoinSplit) for (const uint256& cm : js.commitments) tree.append(cm); return Receipt(job, true, "ok", 0, "", false, tree.root().GetHex(), Hex(Encode(tree))); }
    UniValue SaplingAppend(const UniValue& job) const { if (!Field(job, "previousOutputs").empty()) throw WireError("Sapling append has previous output context"); SaplingMerkleTree tree = ReadSapling(String(Field(job, "saplingFrontier"), "saplingFrontier")); for (const CTransaction& tx : current.block.vtx) for (const OutputDescription& output : tx.vShieldedOutput) tree.append(output.cmu); return Receipt(job, true, "ok", 0, "", false, "", "", tree.root().GetHex(), Hex(Encode(tree))); }
    UniValue CoinbaseRecovery(const UniValue& job, uint64_t height) const {
        if (Natural(Field(job, "txIndex"), "txIndex", 0) != 0 || Natural(Field(job, "joinSplitIndex"), "joinSplitIndex", 0) != 0 ||
            !Field(job, "previousOutputs").empty() || !Field(job, "sproutAnchorTrees").empty() ||
            !String(Field(job, "sproutFrontier"), "sproutFrontier").empty() || !String(Field(job, "saplingFrontier"), "saplingFrontier").empty())
            throw WireError("coinbase recovery has foreign context");
        const CTransaction& coinbase = current.block.vtx[0];
        if (!coinbase.IsCoinBase()) return Receipt(job, false, "not_coinbase");
        const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
        if (!consensus.NetworkUpgradeActive(static_cast<int>(height), Consensus::UPGRADE_SAPLING)) return Receipt(job, false, "sapling_inactive");
        const uint256 zero_ovk;
        UniValue recovered(UniValue::VARR);
        for (size_t i = 0; i < coinbase.vShieldedOutput.size(); ++i) {
            const OutputDescription& output = coinbase.vShieldedOutput[i];
            const boost::optional<libzcash::SaplingOutgoingPlaintext> outgoing = libzcash::SaplingOutgoingPlaintext::decrypt(
                output.outCiphertext, zero_ovk, output.cv, output.cmu, output.ephemeralKey);
            if (!outgoing) return Receipt(job, false, "coinbase_recovery");
            const boost::optional<libzcash::SaplingNotePlaintext> plaintext = libzcash::SaplingNotePlaintext::decrypt(
                consensus, static_cast<int>(height), output.encCiphertext, output.ephemeralKey, outgoing->esk, outgoing->pk_d, output.cmu);
            if (!plaintext) return Receipt(job, false, "coinbase_recovery");
            const libzcash::SaplingPaymentAddress recipient(plaintext->d, outgoing->pk_d);
            CDataStream encoded(SER_NETWORK, PROTOCOL_VERSION); encoded << recipient;
            if (encoded.size() != 43) throw WireError("source Sapling recipient has noncanonical width");
            UniValue item(UniValue::VOBJ); item.pushKV("outputIndex", Number(static_cast<uint64_t>(i)));
            item.pushKV("recipient", HexStr(encoded.begin(), encoded.end()));
            item.pushKV("value", Number(static_cast<uint64_t>(plaintext->value())));
            item.pushKV("plaintextVersion", Number(static_cast<uint64_t>(plaintext->get_leadbyte()))); recovered.push_back(item);
        }
        return Receipt(job, true, "ok", 0, "", false, "", "", "", "", 0, 0, 0, NULL, NULL, &recovered);
    }
    static uint64_t HistoryNodeCount(uint64_t leaves) {
        uint64_t nodes = 0;
        while (leaves != 0) { nodes += leaves; leaves >>= 1; }
        return nodes;
    }
    static std::vector<std::pair<uint32_t, uint32_t> > HistoryPeaksForLeaves(uint64_t leaves) {
        std::vector<std::pair<uint32_t, uint32_t> > result;
        uint64_t prefix = 0;
        for (int height = 63; height >= 0; --height) {
            const uint64_t span = uint64_t(1) << height;
            if ((leaves & span) == 0) continue;
            const uint64_t position = HistoryNodeCount(prefix + span) - 1;
            if (position > UINT32_MAX) throw WireError("history peak index exceeds source domain");
            result.push_back(std::make_pair(static_cast<uint32_t>(height), static_cast<uint32_t>(position)));
            prefix += span;
        }
        return result;
    }
    UniValue HistoryAppend(const UniValue& job, uint64_t height) const {
        if (Natural(Field(job, "txIndex"), "txIndex", 0) != 0 || Natural(Field(job, "joinSplitIndex"), "joinSplitIndex", 0) != 0 ||
            !Field(job, "previousOutputs").empty() || !Field(job, "sproutAnchorTrees").empty() || !String(Field(job, "sproutFrontier"), "sproutFrontier").empty())
            throw WireError("history append has foreign context");
        const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
        if (!consensus.NetworkUpgradeActive(static_cast<int>(height), Consensus::UPGRADE_HEARTWOOD)) throw WireError("history job precedes source Heartwood activation");
        const int heartwood = consensus.vUpgrades[Consensus::UPGRADE_HEARTWOOD].nActivationHeight;
        const int canopy = consensus.vUpgrades[Consensus::UPGRADE_CANOPY].nActivationHeight;
        const bool reset = static_cast<int>(height) == heartwood || static_cast<int>(height) == canopy;
        const uint32_t branch = CurrentEpochBranchId(static_cast<int>(height), consensus);
        const UniValue& parent = Field(job, "history");
        uint64_t leaves = 0, nodes = 0;
        uint256 parent_root;
        std::vector<uint32_t> indices;
        std::vector<HistoryEntry> entries;
        std::vector<std::pair<uint32_t, uint32_t> > peak_layout;
        if (parent.isNull()) {
            if (!reset) throw WireError("history state is required outside an epoch reset");
            if (static_cast<int>(height) == heartwood && !current.block.hashLightClientRoot.IsNull()) return Receipt(job, false, "history_root");
        } else {
            if (reset) throw WireError("history state must be empty at an epoch reset");
            RequireKeys(parent, {"branchId", "leafCount", "nodeCount", "peaks", "root"});
            if (Natural(Field(parent, "branchId"), "history.branchId", UINT32_MAX) != branch) throw WireError("history branch does not match source era");
            leaves = Natural(Field(parent, "leafCount"), "history.leafCount", UINT32_MAX);
            nodes = Natural(Field(parent, "nodeCount"), "history.nodeCount", UINT32_MAX);
            if (leaves == 0 || nodes != HistoryNodeCount(leaves)) throw WireError("invalid history tree geometry");
            parent_root = Hash32(Field(parent, "root"), "history.root");
            if (current.block.hashLightClientRoot != parent_root) return Receipt(job, false, "history_root");
            const UniValue& peaks = Field(parent, "peaks");
            if (!peaks.isArray()) throw WireError("history peaks must be an array");
            peak_layout = HistoryPeaksForLeaves(leaves);
            if (peaks.size() != peak_layout.size()) throw WireError("history peak count does not match tree geometry");
            for (size_t i = 0; i < peaks.size(); ++i) {
                RequireKeys(peaks[i], {"entry", "index"});
                if (Natural(Field(peaks[i], "index"), "history.peak.index", UINT32_MAX) != peak_layout[i].second) throw WireError("history peak index does not match tree geometry");
                UniValue entry_value(String(Field(peaks[i], "entry"), "history.peak.entry"));
                const std::vector<unsigned char> bytes = HexBytes(entry_value, "history.peak.entry", ENTRY_SERIALIZED_LENGTH, false);
                if (bytes.size() != ENTRY_SERIALIZED_LENGTH) throw WireError("history peak entry has wrong source width");
                HistoryEntry entry = {}; std::copy(bytes.begin(), bytes.end(), entry.bytes);
                indices.push_back(peak_layout[i].second); entries.push_back(entry);
            }
        }
        if (nodes >= UINT32_MAX || leaves >= UINT32_MAX || HistoryNodeCount(leaves + 1) > UINT32_MAX) throw WireError("history append exceeds source capacity");
        SaplingMerkleTree sapling = ReadSapling(String(Field(job, "saplingFrontier"), "saplingFrontier"));
        uint64_t sapling_transactions = 0;
        for (const CTransaction& tx : current.block.vtx) {
            if (!tx.vShieldedSpend.empty() || !tx.vShieldedOutput.empty()) ++sapling_transactions;
            for (const OutputDescription& output : tx.vShieldedOutput) sapling.append(output.cmu);
        }
        CBlockIndex index(current.block);
        const HistoryNode leaf = libzcash::NewLeaf(current.block.GetHash(), current.block.nTime, current.block.nBits, sapling.root(),
            ArithToUint256(GetBlockProof(index)), height, sapling_transactions);
        uint256 root;
        std::vector<HistoryEntry> output_entries = entries;
        std::vector<std::pair<uint32_t, uint32_t> > output_layout = peak_layout;
        if (leaves == 0) {
            if (librustzcash_mmr_hash_node(branch, &leaf, root.begin()) != 0) throw WireError("source history leaf hashing failed");
            output_entries.push_back(libzcash::LeafToEntry(leaf));
            output_layout.push_back(std::make_pair(0U, 0U));
            leaves = 1; nodes = 1;
        } else {
            std::array<HistoryNode, 32> appended = {};
            const uint32_t count = librustzcash_mmr_append(branch, static_cast<uint32_t>(nodes), indices.data(), entries.data(), entries.size(), &leaf, root.begin(), appended.data());
            uint32_t expected = 1; for (uint64_t low = leaves; (low & 1) != 0; low >>= 1) ++expected;
            if (count != expected || count > appended.size()) throw WireError("source history append rejected guarded peak state");
            uint32_t next_index = static_cast<uint32_t>(nodes);
            std::pair<uint32_t, uint32_t> next(0U, next_index++);
            HistoryEntry next_entry = libzcash::LeafToEntry(appended[0]);
            size_t appended_at = 1;
            while (!output_layout.empty() && output_layout.back().first == next.first) {
                const std::pair<uint32_t, uint32_t> left = output_layout.back(); output_layout.pop_back();
                output_entries.pop_back();
                const uint32_t right_index = next.second;
                const uint32_t parent_index = next_index++;
                next = std::make_pair(left.first + 1, parent_index);
                next_entry = libzcash::NodeToEntry(appended[appended_at++], left.second, right_index);
            }
            output_layout.push_back(next); output_entries.push_back(next_entry);
            ++leaves; nodes = HistoryNodeCount(leaves);
        }
        UniValue history(UniValue::VOBJ); history.pushKV("branchId", Number(branch)); history.pushKV("leafCount", Number(leaves)); history.pushKV("nodeCount", Number(nodes)); history.pushKV("root", root.GetHex());
        UniValue peaks(UniValue::VARR);
        for (size_t i = 0; i < output_layout.size(); ++i) {
            UniValue peak(UniValue::VOBJ); peak.pushKV("index", Number(output_layout[i].second));
            peak.pushKV("entry", HistoryEntryHex(output_entries[i])); peaks.push_back(peak);
        }
        history.pushKV("peaks", peaks);
        return Receipt(job, true, "ok", 0, "", false, "", "", "", "", 0, 0, 0, NULL, &history);
    }
    UniValue AnchorTrace(const UniValue& job) const {
        if (!Field(job, "previousOutputs").empty()) throw WireError("anchor trace has previous output context");
        std::map<uint256, SproutMerkleTree> trees;
        const UniValue& anchors = Field(job, "sproutAnchorTrees");
        for (size_t i = 0; i < anchors.size(); ++i) {
            RequireKeys(anchors[i], {"frontier", "root"});
            SproutMerkleTree tree = ReadSprout(String(Field(anchors[i], "frontier"), "anchor.frontier"));
            const uint256 root = Hash32(Field(anchors[i], "root"), "anchor.root");
            if (tree.root() != root || !trees.emplace(root, tree).second) throw WireError("invalid or duplicate Sprout anchor tree");
        }
        UniValue trace(UniValue::VARR);
        for (size_t txi = 0; txi < current.block.vtx.size(); ++txi) {
            TransactionSproutAnchors anchorsForTx;
            for (size_t j = 0; j < current.block.vtx[txi].vJoinSplit.size(); ++j) {
                const JSDescription& js = current.block.vtx[txi].vJoinSplit[j];
                const auto* selected = anchorsForTx.find(js.anchor, trees);
                if (!selected) return Receipt(job, false, "sprout_anchor");
                SproutMerkleTree next = *selected;
                for (const uint256& cm : js.commitments) next.append(cm);
                const uint256 output_root = next.root();
                UniValue item(UniValue::VOBJ);
                item.pushKV("txIndex", Number(static_cast<uint64_t>(txi)));
                item.pushKV("joinSplitIndex", Number(static_cast<uint64_t>(j)));
                item.pushKV("inputRoot", js.anchor.GetHex());
                item.pushKV("inputFrontier", Hex(Encode(*selected)));
                item.pushKV("outputRoot", output_root.GetHex());
                item.pushKV("outputFrontier", Hex(Encode(next)));
                trace.push_back(item);
                anchorsForTx.remember(output_root, std::move(next));
            }
        }
        return Receipt(job, true, "ok", 0, "", false, "", "", "", "", 0, 0, 0, &trace);
    }
};

class OracleState {
public:
    OracleState(const Profile& profile, Parameters& parameters, const std::string& directory) : profile(profile), parameters(parameters), coins(NULL), live(false), raw_dir(boost::filesystem::path(directory) / "raw") {
        const boost::filesystem::path state(directory); if (boost::filesystem::exists(state) && !boost::filesystem::is_empty(state)) throw WireError("state directory must be fresh"); boost::filesystem::create_directories(raw_dir);
        mapArgs["-datadir"] = state.string(); mapArgs["-checkpoints"] = "0"; mapArgs["-ibdskiptxverification"] = "0"; mapArgs["-txindex"] = "0"; mapArgs["-insightexplorer"] = "0"; ClearDatadirCache(); SetupEnvironment(); fCheckpointsEnabled = false; fIBDSkipTxVerification = false; fCheckBlockIndex = false; fImporting = false; fReindex = false;
        try { boost::filesystem::create_directories(GetDataDir() / "blocks"); pblocktree = new CBlockTreeDB(1 << 20, false, true); coins = new CCoinsViewDB(1 << 23, false, true); pcoinsTip = new CCoinsViewCache(coins); if (!InitBlockIndex(parameters.chainparams())) throw WireError("source genesis initialization failed"); Remember(ParseBlock(parameters.chainparams().GenesisBlock()), 0); live = true; } catch (...) { Cleanup(); throw; }
    }
    ~OracleState() { Cleanup(); }
    struct Validation { bool accepted = false; bool operational = false; std::string code; std::string stage; UniValue records = UniValue(UniValue::VARR); };
    Validation Validate(const ParsedBlock& parsed, bool commit) {
        Validation result; CValidationState state; CAmount transparent_delta = 0;
        {
            LOCK(cs_main);
            if (chainActive.Tip() == NULL || parsed.block.hashPrevBlock != chainActive.Tip()->GetBlockHash()) {
                result.operational = true; result.code = "parent-not-active-tip"; result.stage = "oracle-precondition"; return result;
            }
            if (OutsideEra(profile, static_cast<uint64_t>(chainActive.Height()) + 1)) {
                result.operational = true; result.code = "unsupported-nu5"; result.stage = "oracle-capability"; return result;
            }
            const bool header = CheckBlockHeader(parsed.block, state, parameters.chainparams(), true);
            Record(result.records, "CheckBlockHeader", header, state); if (!header) return Finish(state, "CheckBlockHeader", result);
            state = CValidationState();
            const bool contextual = TestBlockValidity(state, parameters.chainparams(), parsed.block, chainActive.Tip(), true);
            Record(result.records, "TestBlockValidity", contextual, state); if (!contextual) return Finish(state, "TestBlockValidity", result);
            if (commit) transparent_delta = SourceTracker::TransparentDelta(parsed.block, chainActive.Height() + 1);
        }
        if (!commit) { result.accepted = true; result.code = "valid"; result.stage = "TestBlockValidity"; return result; }
        state = CValidationState();
        const bool processed = ProcessNewBlock(state, parameters.chainparams(), NULL, &parsed.block, true, NULL);
        Record(result.records, "ProcessNewBlock", processed, state); if (!processed || !state.IsValid()) return Finish(state, "ProcessNewBlock", result);
        Remember(parsed, transparent_delta);
        result.accepted = true; result.code = "accepted"; result.stage = "ProcessNewBlock"; return result;
    }
    void EmitSnapshot() const {
        LOCK(cs_main);
        const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
        const int height = chainActive.Height();
        std::string era = "sprout";
        for (const std::pair<const char*, Consensus::UpgradeIndex>& item : std::vector<std::pair<const char*, Consensus::UpgradeIndex> >{{"overwinter", Consensus::UPGRADE_OVERWINTER}, {"sapling", Consensus::UPGRADE_SAPLING}, {"blossom", Consensus::UPGRADE_BLOSSOM}, {"heartwood", Consensus::UPGRADE_HEARTWOOD}, {"canopy", Consensus::UPGRADE_CANOPY}})
            if (consensus.NetworkUpgradeActive(height, item.second)) era = item.first;
        UniValue history, peaks(UniValue::VARR);
        if (consensus.NetworkUpgradeActive(height, Consensus::UPGRADE_HEARTWOOD)) {
            const uint32_t branch = CurrentEpochBranchId(height, consensus);
            const uint64_t nodes = pcoinsTip->GetHistoryLength(branch);
            if (nodes > UINT32_MAX) throw WireError("source history exceeds its node domain");
            const int start = consensus.NetworkUpgradeActive(height, Consensus::UPGRADE_CANOPY) ?
                consensus.vUpgrades[Consensus::UPGRADE_CANOPY].nActivationHeight : consensus.vUpgrades[Consensus::UPGRADE_HEARTWOOD].nActivationHeight;
            history.setObject(); history.pushKV("branchId", Number(branch)); history.pushKV("leafCount", Number(height - start + 1));
            history.pushKV("nodeCount", Number(nodes)); history.pushKV("root", pcoinsTip->GetHistoryRoot(branch).GetHex());
            for (const auto& peak : HistoryPeaks(branch, static_cast<uint32_t>(nodes))) {
                UniValue entry(UniValue::VOBJ); entry.pushKV("index", Number(peak.first));
                entry.pushKV("entry", HistoryEntryHex(peak.second)); peaks.push_back(entry);
            }
        }
        tracker.Emit(profile, era, history, peaks);
    }
private:
    const Profile& profile; Parameters& parameters; CCoinsViewDB* coins; bool live;
    boost::filesystem::path raw_dir;
    SourceTracker tracker;
    std::vector<std::pair<uint32_t, HistoryEntry> > HistoryPeaks(uint32_t branch, uint32_t node_count) const {
        std::vector<std::pair<uint32_t, HistoryEntry> > result;
        if (node_count == 0) return result;
        if (node_count == 1) { result.emplace_back(0, libzcash::LeafToEntry(pcoinsTip->GetHistoryAt(branch, 0))); return result; }
        uint32_t bits = node_count + 1, altitude = 0;
        while (bits >>= 1) ++altitude;
        if (altitude == 0 || altitude >= 31) throw WireError("history peak geometry outside source domain");
        --altitude;
        uint32_t peak = (uint32_t(1) << (altitude + 1)) - 2;
        while (altitude != 0) {
            if (peak >= node_count) { peak -= uint32_t(1) << altitude; --altitude; }
            if (peak < node_count) {
                const HistoryNode node = pcoinsTip->GetHistoryAt(branch, peak);
                const HistoryEntry entry = altitude == 0 ? libzcash::LeafToEntry(node) : libzcash::NodeToEntry(node, peak - (uint32_t(1) << altitude), peak - 1);
                result.emplace_back(peak, entry);
                peak += (uint32_t(1) << (altitude + 1)) - 1;
            }
        }
        return result;
    }
    void Remember(const ParsedBlock& parsed, CAmount delta) {
        char filename[32]; std::snprintf(filename, sizeof(filename), "%010llu.raw", static_cast<unsigned long long>(chainActive.Height()));
        WriteFile(raw_dir / filename, parsed.raw);
        tracker.Remember(parsed.block, parsed.raw_sha256, delta);
    }
    static void Record(UniValue& records, const std::string& call, bool ok, const CValidationState& state) { UniValue item(UniValue::VOBJ); item.pushKV("call", call); item.pushKV("ok", UniValue(ok)); item.pushKV("rejectCode", Number(static_cast<uint64_t>(state.GetRejectCode()))); item.pushKV("reason", state.GetRejectReason().empty() ? (ok ? "valid" : "source-error") : state.GetRejectReason()); records.push_back(item); }
    static Validation Finish(const CValidationState& state, const std::string& stage, Validation result) { result.stage = stage; result.code = state.GetRejectReason().empty() ? "source-operational-failure" : state.GetRejectReason(); result.operational = !state.IsInvalid(); return result; }
    void Cleanup() { if (!live && pcoinsTip == NULL && pblocktree == NULL) return; UnloadBlockIndex(); delete pcoinsTip; pcoinsTip = NULL; delete coins; coins = NULL; delete pblocktree; pblocktree = NULL; live = false; }
};

static void SolveHeader(CBlock& block, const Consensus::Params& consensus, bool rebuild_merkle) {
    if (rebuild_merkle) block.hashMerkleRoot = block.BuildMerkleTree();
    arith_uint256 target; target.SetCompact(block.nBits);
    const unsigned int n = consensus.nEquihashN, k = consensus.nEquihashK;
    eh_HashState base;
    EhInitialiseState(n, k, base);
    CEquihashInput input(block); CDataStream serialized(SER_NETWORK, PROTOCOL_VERSION); serialized << input;
    base.Update(reinterpret_cast<const unsigned char*>(&serialized[0]), serialized.size());
    for (uint64_t nonce = 0;; ++nonce) {
        block.nNonce = ArithToUint256(arith_uint256(nonce));
        eh_HashState state = base;
        state.Update(block.nNonce.begin(), block.nNonce.size());
        const bool found = EhOptimisedSolveUncancellable(n, k, state, [&](std::vector<unsigned char> solution) {
            block.nSolution = solution;
            return UintToArith256(block.GetHash()) <= target;
        });
        if (found) return;
        if (nonce == UINT64_MAX) throw WireError("configured Equihash solver exhausted nonce domain");
    }
}
static UniValue MutateBlock(const Profile& profile, Parameters& parameters, const UniValue& raw_value, const std::string& kind, uint64_t seed) {
    const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
    if (profile.Mainnet() || consensus.nEquihashN != 48 || consensus.nEquihashK != 5) throw WireError("mutate is restricted to configured48,5");
    ParsedBlock parsed = ParseBlock(raw_value); CBlock block = parsed.block; std::string target = "transaction";
    if (kind == "header_version") { block.nVersion ^= static_cast<int32_t>(uint32_t(seed ? seed : 1)) | static_cast<int32_t>(0x80000000U); SolveHeader(block, consensus, true); target = "header"; }
    else if (kind == "merkle") { block.BuildMerkleTree(); block.hashMerkleRoot.begin()[static_cast<size_t>(seed % 32)] ^= 1; SolveHeader(block, consensus, false); target = "header"; }
    else if (kind == "joinsplit_signature") {
        size_t tx_index = SIZE_MAX; for (size_t i = 0; i < block.vtx.size(); ++i) if (!block.vtx[i].vJoinSplit.empty()) { tx_index = i; break; } if (tx_index == SIZE_MAX) throw WireError("block has no JoinSplit signature");
        CMutableTransaction tx(block.vtx[tx_index]); tx.joinSplitSig.bytes[static_cast<size_t>(seed % sizeof(tx.joinSplitSig.bytes))] ^= 1; block.vtx[tx_index] = CTransaction(tx);
    } else if (kind == "sapling_proof") {
        bool found = false;
        for (size_t i = 0; i < block.vtx.size() && !found; ++i) {
            CMutableTransaction tx(block.vtx[i]);
            if (!tx.vShieldedSpend.empty()) { SpendDescription& spend = tx.vShieldedSpend[static_cast<size_t>(seed % tx.vShieldedSpend.size())]; spend.zkproof[static_cast<size_t>(seed % spend.zkproof.size())] ^= 1; found = true; }
            else if (!tx.vShieldedOutput.empty()) { OutputDescription& output = tx.vShieldedOutput[static_cast<size_t>(seed % tx.vShieldedOutput.size())]; output.zkproof[static_cast<size_t>(seed % output.zkproof.size())] ^= 1; found = true; }
            if (found) block.vtx[i] = CTransaction(tx);
        }
        if (!found) throw WireError("block has no Sapling proof");
    } else if (kind == "script") {
        bool found = false;
        for (size_t i = 0; i < block.vtx.size() && !found; ++i) {
            CMutableTransaction tx(block.vtx[i]);
            if (!block.vtx[i].IsCoinBase()) for (size_t j = 0; j < tx.vin.size(); ++j) if (!tx.vin[j].scriptSig.empty()) { tx.vin[j].scriptSig[static_cast<size_t>(seed % tx.vin[j].scriptSig.size())] ^= 1; found = true; break; }
            if (found) block.vtx[i] = CTransaction(tx);
        }
        if (!found) throw WireError("block has no mutable transparent script");
    } else if (kind == "expiry") {
        bool found = false;
        for (size_t i = 0; i < block.vtx.size() && !found; ++i) {
            CMutableTransaction tx(block.vtx[i]);
            if (tx.fOverwintered && !block.vtx[i].IsCoinBase()) { tx.nExpiryHeight = static_cast<uint32_t>(seed ? seed - 1 : 0); found = true; block.vtx[i] = CTransaction(tx); }
        }
        if (!found) throw WireError("block has no expirable transaction");
    } else if (kind == "coinbase_value") {
        CMutableTransaction tx(block.vtx[0]); if (tx.vout.empty()) throw WireError("coinbase has no output value");
        tx.vout[static_cast<size_t>(seed % tx.vout.size())].nValue += 1; block.vtx[0] = CTransaction(tx);
    } else throw WireError("unsupported mutation kind");
    if (target != "header") SolveHeader(block, consensus, true);
    ParsedBlock result = ParseBlock(block);
    UniValue out = Reply("ok"); out.pushKV("rawBlock", Hex(result.raw)); out.pushKV("target", target); return out;
}
static void ServePrimitives(const Profile& profile, Parameters& parameters, bool compare_signatures) { PrimitiveBridge bridge(profile, parameters, compare_signatures); bool closed = false; std::string line; for (BoundedLine input; !closed && (input = ReadBoundedLine(line)).got;) { UniValue response; try { if (input.too_long || !input.terminated || (!line.empty() && line.back() == '\r')) throw WireError("invalid bounded LF frame"); UniValue request; if (!request.read(line) || !request.isObject()) throw WireError("invalid JSON"); RequireSchema(request); const std::string command = String(Field(request, "command"), "command"); if (command == "hello") { RequireKeys(request, {"command", "schemaVersion"}); response = bridge.Hello(); } else if (command == "project") response = bridge.Project(request); else if (command == "execute") response = bridge.Execute(request); else if (command == "mutate") { RequireKeys(request, {"command", "kind", "rawBlock", "schemaVersion", "seed"}); response = MutateBlock(profile, parameters, Field(request, "rawBlock"), String(Field(request, "kind"), "kind"), Natural(Field(request, "seed"), "seed", UINT64_MAX)); } else if (command == "close") { RequireKeys(request, {"command", "schemaVersion"}); response = Reply("closed"); closed = true; } else throw WireError("unsupported primitive command"); } catch (const std::exception& error) { response = Operational(error.what()); } std::cout << response.write() << "\n" << std::flush; } }
static void ServeOracle(const Profile& profile, Parameters& parameters, const std::string& state_dir) {
    noui_connect();
    OracleState state(profile, parameters, state_dir); bool closed = false; std::string line;
    for (BoundedLine input; !closed && (input = ReadBoundedLine(line)).got;) {
        try {
            if (input.too_long || !input.terminated || (!line.empty() && line.back() == '\r')) throw WireError("invalid bounded LF frame");
            UniValue request; if (!request.read(line) || !request.isObject()) throw WireError("invalid JSON");
            RequireSchema(request); const std::string command = String(Field(request, "command"), "command");
            if (command == "snapshot") { RequireKeys(request, {"command", "schemaVersion"}); state.EmitSnapshot(); continue; }
            UniValue response;
            if (command == "hello") { RequireKeys(request, {"command", "schemaVersion"}); PrimitiveBridge bridge(profile, parameters); response = bridge.Hello(); }
            else if (command == "validate") {
                RequireKeys(request, {"command", "commit", "rawBlock", "schemaVersion"});
                ParsedBlock parsed = ParseBlock(Field(request, "rawBlock"));
                OracleState::Validation result = state.Validate(parsed, Bool(Field(request, "commit"), "commit"));
                response = Reply(result.accepted ? "accepted" : result.operational ? "operational" : "rejected");
                response.pushKV("code", result.code); response.pushKV("stage", result.stage); response.pushKV("records", result.records);
                if (result.accepted) { response.pushKV("blockHash", parsed.block.GetHash().GetHex()); response.pushKV("height", Number(chainActive.Height())); }
            } else if (command == "close") { RequireKeys(request, {"command", "schemaVersion"}); response = Reply("closed"); closed = true; }
            else throw WireError("unsupported oracle command");
            std::cout << response.write() << "\n" << std::flush;
        } catch (const std::exception& error) { std::cout << Operational(error.what()).write() << "\n" << std::flush; }
    }
}
static void Usage() {
    std::cerr << "historical-era-modern describe --network mainnet|testnet|regtest\n"
              << "historical-era-modern primitives|compare-signatures|oracle --profile FILE --params DIR [--state-dir FRESH]\n"
              << "historical-era-modern generate --profile FILE --params DIR --output CORPUS --height N --seed N"
              << " [--funded-sprout-height 101]\n";
}
} // namespace
using namespace historical_eras;
#include "generator_modern.hpp"

int main(int argc, char** argv) {
    try {
        if (argc < 2) { Usage(); return 2; }
        const std::string mode(argv[1]);
        std::map<std::string, std::string> options;
        const std::set<std::string> allowed = {
            "--network", "--profile", "--params", "--state-dir", "--output", "--height", "--seed",
            "--funded-sprout-height"
        };
        for (int i = 2; i < argc; i += 2) {
            const std::string key(argv[i]);
            if (!allowed.count(key) || i + 1 == argc || !options.emplace(key, argv[i + 1]).second) throw WireError("invalid or duplicate option");
        }
        if (mode == "describe") {
            if (options.size() != 1 || !options.count("--network")) throw WireError("describe requires only --network");
            std::cout << DescribeSource(options.at("--network")).write() << "\n"; return 0;
        }
        const bool compare_signatures = mode == "compare-signatures";
        std::set<std::string> expected = {"--profile", "--params"};
        if (mode == "oracle") expected.insert("--state-dir");
        else if (mode == "generate") {
            expected.insert("--output");
            expected.insert("--height");
            expected.insert("--seed");
            if (options.count("--funded-sprout-height")) expected.insert("--funded-sprout-height");
        }
        else if (mode != "primitives" && !compare_signatures) throw WireError("unknown mode");
        if (options.size() != expected.size()) throw WireError("mode option set mismatch");
        for (const std::string& key : expected) if (!options.count(key) || options.at(key).empty()) throw WireError("missing mode option");
        Profile profile = Profile::Load(options.at("--profile")); Parameters parameters(profile, options.at("--params"));
        if (mode == "primitives" || compare_signatures) ServePrimitives(profile, parameters, compare_signatures);
        else if (mode == "oracle") ServeOracle(profile, parameters, options.at("--state-dir"));
        else {
            if (profile.Mainnet()) throw WireError("public Mainnet history must be captured, not fixture-mined");
            UniValue height, seed;
            if (!height.setNumStr(options.at("--height")) || !seed.setNumStr(options.at("--seed"))) throw WireError("invalid generation number");
            const uint32_t last = static_cast<uint32_t>(Natural(height, "height", UINT32_MAX));
            if (OutsideEra(profile, last)) throw WireError("use the NU5 fixture generator at or above NU5");
            boost::optional<uint32_t> funded_sprout_height;
            if (options.count("--funded-sprout-height")) {
                UniValue funded;
                if (!funded.setNumStr(options.at("--funded-sprout-height"))) throw WireError("invalid funded Sprout height");
                funded_sprout_height = static_cast<uint32_t>(
                    Natural(funded, "funded-sprout-height", UINT32_MAX));
            }
            GenerateModern(profile, parameters, options.at("--output"), last,
                Natural(seed, "seed", UINT64_MAX), funded_sprout_height);
        }
        return 0;
    } catch (const std::exception& error) { std::cerr << "historical-era-modern: " << error.what() << "\n"; return 1; }
}
