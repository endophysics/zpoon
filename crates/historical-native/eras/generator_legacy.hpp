#ifndef ZPOON_HISTORICAL_ERAS_GENERATOR_LEGACY_HPP
#define ZPOON_HISTORICAL_ERAS_GENERATOR_LEGACY_HPP

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <cstdio>
#include <fstream>
#include <memory>
#include <set>
#include <sstream>
#include <vector>

#include <boost/filesystem.hpp>

#include "keystore.h"
#include "miner.h"
#include "script/sign.h"
#include "script/standard.h"
#include "transaction_builder.h"
#include "zcash/NoteEncryption.hpp"
#include "utiltime.h"

// This header is included inside the adapter's anonymous namespace, after its
// Profile, Parameters, ParsedBlock, and OracleState declarations.
namespace legacy_generator {

struct Prefix {
    uint32_t height;
    std::string hash;
    std::string sha;
};

struct Keys {
    CKey transparent;
    CBasicKeyStore store;
    libzcash::SproutSpendingKey sprout;
    std::array<unsigned char, crypto_sign_SECRETKEYBYTES> deposit_secret;
    std::array<unsigned char, crypto_sign_SECRETKEYBYTES> spend_secret;
    uint256 deposit_public;
    uint256 spend_public;

    static uint256 Derive(uint64_t seed, const char* label, uint32_t counter = 0) {
        CSHA256 hash;
        hash.Write(reinterpret_cast<const unsigned char*>(label), std::strlen(label));
        std::array<unsigned char, 12> suffix = {{0}};
        for (size_t i = 0; i < 8; ++i) suffix[i] = static_cast<unsigned char>(seed >> (8 * i));
        for (size_t i = 0; i < 4; ++i) suffix[8 + i] = static_cast<unsigned char>(counter >> (8 * i));
        hash.Write(suffix.data(), suffix.size());
        uint256 value;
        hash.Finalize(value.begin());
        return value;
    }

    explicit Keys(uint64_t seed) {
        for (uint32_t attempt = 0;; ++attempt) {
            const uint256 material = Derive(seed, "historical-fixture-v2:transparent", attempt);
            transparent.Set(material.begin(), material.end(), true);
            if (transparent.IsValid()) break;
        }
        if (!store.AddKey(transparent)) throw WireError("could not register deterministic fixture key");
        uint256 sprout_material = Derive(seed, "historical-fixture-v2:sprout");
        sprout_material.begin()[0] &= 0x0f;
        sprout = libzcash::SproutSpendingKey(uint252(sprout_material));
        const uint256 deposit_seed = Derive(seed, "historical-fixture-v2:phgr-deposit");
        const uint256 spend_seed = Derive(seed, "historical-fixture-v2:phgr-spend");
        if (crypto_sign_seed_keypair(deposit_public.begin(), deposit_secret.data(), deposit_seed.begin()) != 0 ||
            crypto_sign_seed_keypair(spend_public.begin(), spend_secret.data(), spend_seed.begin()) != 0)
            throw WireError("could not derive deterministic JoinSplit keys");
    }

    CScript Script() const { return GetScriptForDestination(transparent.GetPubKey().GetID()); }
    CTxDestination Destination() const { return transparent.GetPubKey().GetID(); }
};

static uint32_t ActivationHeight(const Profile& profile, const char* name) {
    const UniValue& item = Field(profile.Activations(), name);
    if (item.isNull()) throw WireError(std::string("generator requires activation: ") + name);
    return static_cast<uint32_t>(Natural(item, name, UINT32_MAX));
}


static std::string RelativeBlock(uint32_t height) {
    char value[32];
    std::snprintf(value, sizeof(value), "blocks/%010u.raw", height);
    return value;
}

static std::string RelativeControl(const std::string& name) {
    return std::string("controls/") + name + ".raw";
}

static void AppendLine(const boost::filesystem::path& path, const UniValue& value) {
    std::ofstream out(path.string(), std::ios::out | std::ios::app | std::ios::binary);
    if (!out) throw WireError("could not open corpus index for append");
    out << value.write() << '\n';
    if (!out) throw WireError("could not append corpus index");
}

static void Solve(CBlock& block, const Consensus::Params& consensus, uint64_t seed) {
    block.hashMerkleRoot = block.BuildMerkleTree();
    MineEquihashHeader<crypto_generichash_blake2b_state>(block, consensus, seed,
        [](crypto_generichash_blake2b_state& state, const unsigned char* bytes, size_t count) {
            crypto_generichash_blake2b_update(&state, bytes, count);
        });
}

static CBlock NewBlock(Parameters& parameters, const CScript& miner_script,
                       const std::vector<CTransaction>& transactions, uint64_t seed) {
    std::unique_ptr<CBlockTemplate> tmpl(CreateNewBlock(parameters.chainparams(), miner_script));
    if (!tmpl) throw WireError("source miner did not create a block template");
    CBlock block = tmpl->block;
    CBlockIndex* parent = chainActive.Tip();
    if (parent == NULL) throw WireError("source chain has no active tip");
    const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
    const int height = parent->nHeight + 1;
    const int64_t spacing = consensus.NetworkUpgradeActive(height, Consensus::UPGRADE_BLOSSOM)
        ? consensus.nPostBlossomPowTargetSpacing : consensus.nPreBlossomPowTargetSpacing;
    const int64_t time = std::max(parent->GetMedianTimePast() + 1, parent->GetBlockTime() + spacing);
    if (time <= 0 || time > UINT32_MAX) throw WireError("generated block time outside source domain");
    block.vtx.resize(1);
    block.vtx.insert(block.vtx.end(), transactions.begin(), transactions.end());
    block.hashPrevBlock = parent->GetBlockHash();
    block.nTime = static_cast<uint32_t>(time);
    block.nBits = GetNextWorkRequired(parent, &block, consensus);
    SaplingMerkleTree sapling;
    const uint256 active_sapling = pcoinsTip->GetBestAnchor(SAPLING);
    if (!pcoinsTip->GetSaplingAnchorAt(active_sapling, sapling)) throw WireError("source state lacks active Sapling frontier");
    for (const CTransaction& tx : block.vtx) for (const OutputDescription& output : tx.vShieldedOutput) sapling.append(output.cm);
    block.hashFinalSaplingRoot = sapling.root();
    Solve(block, consensus, seed);
    return block;
}

static void SignJoinSplit(CMutableTransaction& tx, const std::array<unsigned char, crypto_sign_SECRETKEYBYTES>& secret,
                          uint32_t height, const Consensus::Params& consensus) {
    CScript empty;
    const uint256 sighash = SignatureHash(empty, CTransaction(tx), NOT_AN_INPUT, SIGHASH_ALL, 0,
        CurrentEpochBranchId(static_cast<int>(height), consensus));
    if (crypto_sign_detached(tx.joinSplitSig.data(), NULL, sighash.begin(), 32, secret.data()) != 0)
        throw WireError("could not sign source JoinSplit");
}

static void SignTransparent(CMutableTransaction& tx, CBasicKeyStore& store, const CScript& script,
                            CAmount amount, uint32_t height, const Consensus::Params& consensus) {
    CTransaction current(tx);
    SignatureData signature;
    if (!ProduceSignature(TransactionSignatureCreator(&store, &current, 0, amount, SIGHASH_ALL), script, signature,
            CurrentEpochBranchId(static_cast<int>(height), consensus)))
        throw WireError("could not sign source transparent transaction");
    UpdateTransaction(tx, 0, signature);
}

static CTransaction Deposit(Keys& keys, uint32_t height, const Consensus::Params& consensus,
                            const COutPoint& coin, CAmount value, CAmount note_value) {
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> outputs;
    outputs[0] = libzcash::JSOutput(keys.sprout.address(), note_value);
    CMutableTransaction tx;
    tx.nVersion = 2;
    tx.vin.emplace_back(coin);
    tx.vout.emplace_back(value - note_value, keys.Script());
    tx.joinSplitPubKey = keys.deposit_public;
    tx.vJoinSplit.emplace_back(false, *pzcashParams, tx.joinSplitPubKey, SproutMerkleTree().root(),
        inputs, outputs, note_value, 0);
    SignJoinSplit(tx, keys.deposit_secret, height, consensus);
    SignTransparent(tx, keys.store, keys.Script(), value, height, consensus);
    return CTransaction(tx);
}

static CTransaction ContextualTransparent(Keys& keys, const Consensus::Params& consensus, uint32_t height,
                                          const COutPoint& coin, CAmount value) {
    TransactionBuilder builder(consensus, static_cast<int>(height), &keys.store, pzcashParams, pcoinsTip, &cs_main);
    builder.SetFee(0);
    builder.SetExpiryHeight(height);
    builder.AddTransparentInput(coin, keys.Script(), value);
    CTxDestination destination = keys.Destination();
    builder.AddTransparentOutput(destination, 1);
    builder.SendChangeTo(destination);
    CMutableTransaction tx(builder.Build().GetTxOrThrow());
    if (tx.vout.empty()) throw WireError("source builder omitted OP_RETURN fixture output");
    const std::vector<unsigned char> marker = {0x50, 0x35};
    tx.vout[0].scriptPubKey = CScript() << OP_RETURN << marker;
    SignTransparent(tx, keys.store, keys.Script(), value, height, consensus);
    return CTransaction(tx);
}

static CTransaction OverwinterMultiJoinSplit(Keys& keys, uint32_t height, const Consensus::Params& consensus) {
    SproutMerkleTree frontier;
    const uint256 active = pcoinsTip->GetBestAnchor(SPROUT);
    if (!pcoinsTip->GetSproutAnchorAt(active, frontier)) throw WireError("source state lacks Sprout frontier");
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> outputs;
    outputs[0] = libzcash::JSOutput(keys.sprout.address(), 0);
    CMutableTransaction tx;
    tx.fOverwintered = true;
    tx.nVersion = OVERWINTER_TX_VERSION;
    tx.nVersionGroupId = OVERWINTER_VERSION_GROUP_ID;
    tx.nExpiryHeight = height;
    tx.joinSplitPubKey = keys.spend_public;
    tx.vJoinSplit.emplace_back(false, *pzcashParams, tx.joinSplitPubKey, frontier.root(), inputs, outputs, 0, 0);
    for (const uint256& commitment : tx.vJoinSplit[0].commitments) frontier.append(commitment);
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> next_inputs;
    tx.vJoinSplit.emplace_back(false, *pzcashParams, tx.joinSplitPubKey, frontier.root(), next_inputs, outputs, 0, 0);
    SignJoinSplit(tx, keys.spend_secret, height, consensus);
    return CTransaction(tx);
}

struct SproutSpend {
    CTransaction transaction;
};

static SproutSpend MultiJoinSplitSpend(const Keys& keys, uint32_t height, const Consensus::Params& consensus,
                                       const libzcash::SproutNote& note, const SproutWitness& witness,
                                       const SproutMerkleTree& prior) {
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> first_inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> first_outputs;
    first_inputs[0] = libzcash::JSInput(witness, note, keys.sprout);
    first_outputs[0] = libzcash::JSOutput(keys.sprout.address(), note.value());
    CMutableTransaction tx;
    tx.nVersion = 2;
    tx.joinSplitPubKey = keys.spend_public;
    tx.vJoinSplit.emplace_back(false, *pzcashParams, tx.joinSplitPubKey, witness.root(),
        first_inputs, first_outputs, 0, 0);
    const JSDescription& first = tx.vJoinSplit[0];
    SproutMerkleTree intermediate = prior;
    SproutWitness chained;
    for (size_t i = 0; i < first.commitments.size(); ++i) {
        intermediate.append(first.commitments[i]);
        if (i == 0) chained = intermediate.witness(); else chained.append(first.commitments[i]);
    }
    ZCNoteDecryption decryptor(keys.sprout.receiving_key());
    const libzcash::SproutNotePlaintext plaintext = libzcash::SproutNotePlaintext::decrypt(decryptor,
        first.ciphertexts[0], first.ephemeralKey, first.h_sig(*pzcashParams, tx.joinSplitPubKey), 0);
    const libzcash::SproutNote chained_note = plaintext.note(keys.sprout.address());
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> second_inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> second_outputs;
    second_inputs[0] = libzcash::JSInput(chained, chained_note, keys.sprout);
    tx.vout.emplace_back(static_cast<CAmount>(chained_note.value()), keys.Script());
    tx.vJoinSplit.emplace_back(false, *pzcashParams, tx.joinSplitPubKey, chained.root(),
        second_inputs, second_outputs, 0, chained_note.value());
    SignJoinSplit(tx, keys.spend_secret, height, consensus);
    return {CTransaction(tx)};
}

static ParsedBlock ReadBlock(const boost::filesystem::path& output, uint32_t height) {
    const std::vector<unsigned char> raw = ReadBytes(output / RelativeBlock(height));
    UniValue encoded(Hex(raw));
    return ParseBlock(encoded);
}

static UniValue LegacyRequest(const ParsedBlock& parsed, bool commit) {
    UniValue request(UniValue::VOBJ);
    request.pushKV("command", "validate");
    request.pushKV("commit", UniValue(commit));
    request.pushKV("rawBlock", Hex(parsed.raw));
    request.pushKV("schemaVersion", Number(2));
    return request;
}

static void RequireAccepted(const UniValue& reply, const char* context) {
    if (!reply.exists("outcome") || String(reply["outcome"], "outcome") != "accepted")
        throw WireError(std::string(context) + ": source rejected generated block: " + reply.write());
}

static void WritePrefixRow(const boost::filesystem::path& output, const Prefix& row) {
    UniValue item(UniValue::VOBJ);
    item.pushKV("height", Number(row.height));
    item.pushKV("blockHash", row.hash);
    item.pushKV("rawSha256", row.sha);
    item.pushKV("path", RelativeBlock(row.height));
    AppendLine(output / "prefix.index.jsonl", item);
}

static std::vector<uint32_t> Selected(const Profile& profile, uint32_t last) {
    std::set<uint32_t> heights;
    heights.insert(0);
    for (const char* era : {"overwinter", "sapling", "blossom", "heartwood", "canopy"}) {
        const uint32_t activation = ActivationHeight(profile, era);
        for (int offset = -1; offset <= 1; ++offset) {
            const int value = static_cast<int>(activation) + offset;
            if (value >= 0 && static_cast<uint32_t>(value) <= last) heights.insert(static_cast<uint32_t>(value));
        }
    }
    return std::vector<uint32_t>(heights.begin(), heights.end());
}

static void WriteManifest(const Profile& profile, const boost::filesystem::path& output, uint32_t last,
                          uint64_t seed, const Keys& keys, const std::string& source_pin) {
    UniValue manifest(UniValue::VOBJ);
    manifest.pushKV("schemaVersion", Number(2));
    manifest.pushKV("profileId", profile.id);
    manifest.pushKV("profileSha256", profile.sha256);
    manifest.pushKV("sourcePin", source_pin);
    manifest.pushKV("firstHeight", Number(0));
    manifest.pushKV("lastHeight", Number(last));
    manifest.pushKV("receivedAt", Number(static_cast<uint64_t>(GetTime())));
    manifest.pushKV("indexSha256", FileSha256(output / "prefix.index.jsonl"));
    manifest.pushKV("controlsSha256", FileSha256(output / "controls.index.jsonl"));
    UniValue snapshots(UniValue::VARR);
    for (uint32_t height : Selected(profile, last)) snapshots.push_back(Number(height));
    manifest.pushKV("selectedSnapshots", snapshots);
    UniValue public_keys(UniValue::VOBJ);
    const CPubKey transparent_public = keys.transparent.GetPubKey();
    public_keys.pushKV("transparentPubKey", HexStr(transparent_public.begin(), transparent_public.end()));
    CDataStream sprout(SER_NETWORK, PROTOCOL_VERSION); sprout << keys.sprout.address();
    public_keys.pushKV("sproutAddress", HexStr(sprout.begin(), sprout.end()));
    public_keys.pushKV("depositJoinSplitPubKey", keys.deposit_public.GetHex());
    public_keys.pushKV("spendJoinSplitPubKey", keys.spend_public.GetHex());
    UniValue generation(UniValue::VOBJ);
    generation.pushKV("lane", "generator");
    generation.pushKV("keyDerivation", "historical-fixture-v2");
    generation.pushKV("legacySourcePin", kSourcePin);
    generation.pushKV("seed", Number(seed));
    generation.pushKV("publicFixtureKeys", public_keys);
    manifest.pushKV("generation", generation);
    UniValue coverage(UniValue::VOBJ);
    coverage.pushKV("fuzzSeeds", UniValue(UniValue::VARR));
    manifest.pushKV("coverage", coverage);
    WriteText(output / "manifest.json", manifest.write());
}

static UniValue ControlReply(const UniValue& reply, const std::string& name) {
    if (!reply.exists("outcome") || String(reply["outcome"], "outcome") != "rejected")
        throw WireError("control was not source-rejected: " + name);
    return reply;
}

static void EmitControl(const Profile& profile, Parameters& parameters, const boost::filesystem::path& output,
                        const std::string& name, uint32_t parent_height, const ParsedBlock& control,
                        const std::string& target, boost::optional<uint32_t> native_kind) {
    const boost::filesystem::path state_path = output / ".legacy-control-state" / name;
    {
        OracleState state(profile, parameters, state_path.string());
        for (uint32_t height = 1; height <= parent_height; ++height) RequireAccepted(state.Validate(LegacyRequest(ReadBlock(output, height), true)), "control parent replay");
        const UniValue reply = ControlReply(state.Validate(LegacyRequest(control, false)), name);
        WriteFile(output / RelativeControl(name), control.raw);
        UniValue row(UniValue::VOBJ);
        row.pushKV("name", name);
        row.pushKV("parentHeight", Number(parent_height));
        row.pushKV("parentHash", ReadBlock(output, parent_height).block.GetHash().GetHex());
        row.pushKV("rawSha256", control.raw_sha256);
        row.pushKV("path", RelativeControl(name));
        row.pushKV("target", target);
        row.pushKV("sourceCode", String(reply["code"], "code"));
        row.pushKV("sourceStage", String(reply["stage"], "stage"));
        row.pushKV("targetedNativeKind", native_kind ? Number(*native_kind) : UniValue());
        AppendLine(output / "controls.index.jsonl", row);
    }
    boost::filesystem::remove_all(state_path);
}

static void GenerateControls(const Profile& profile, Parameters& parameters, const boost::filesystem::path& output,
                             uint64_t seed, Keys& keys, uint32_t last) {
    if (last < 102) return;
    const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
    ParsedBlock deposit = ReadBlock(output, 101);
    ParsedBlock spend = ReadBlock(output, 102);
    if (deposit.block.vtx.size() < 2 || spend.block.vtx.size() < 2) throw WireError("generated PHGR events are absent");
    CBlock bad_ecdsa = deposit.block;
    CMutableTransaction ecdsa(bad_ecdsa.vtx[1]);
    if (ecdsa.vin.empty() || ecdsa.vin[0].scriptSig.empty()) throw WireError("generated transparent signature is absent");
    ecdsa.vin[0].scriptSig[ecdsa.vin[0].scriptSig.size() / 2] ^= 1;
    bad_ecdsa.vtx[1] = CTransaction(ecdsa);
    Solve(bad_ecdsa, consensus, seed ^ 0x1001U);
    EmitControl(profile, parameters, output, "bad-transparent-ecdsa", 100, ParseBlock(bad_ecdsa), "transparent_ecdsa", 1);

    CBlock bad_signature = deposit.block;
    CMutableTransaction signature(bad_signature.vtx[1]);
    signature.joinSplitSig[0] ^= 1;
    bad_signature.vtx[1] = CTransaction(signature);
    Solve(bad_signature, consensus, seed ^ 0x1002U);
    EmitControl(profile, parameters, output, "bad-joinsplit-signature", 100, ParseBlock(bad_signature), "joinsplit_signature", 2);

    CBlock malformed = deposit.block;
    CMutableTransaction proof(malformed.vtx[1]);
    proof.vJoinSplit[0].proof = libzcash::PHGRProof::random_invalid();
    SignJoinSplit(proof, keys.deposit_secret, 101, consensus);
    SignTransparent(proof, keys.store, keys.Script(), ReadBlock(output, 1).block.vtx[0].vout[0].nValue, 101, consensus);
    malformed.vtx[1] = CTransaction(proof);
    Solve(malformed, consensus, seed ^ 0x1003U);
    EmitControl(profile, parameters, output, "malformed-phgr", 100, ParseBlock(malformed), "phgr_proof", 3);

    const JSDescription& deposited = deposit.block.vtx[1].vJoinSplit[0];
    SproutMerkleTree deposit_tree;
    SproutWitness deposit_witness;
    for (size_t i = 0; i < deposited.commitments.size(); ++i) {
        deposit_tree.append(deposited.commitments[i]);
        if (i == 0) deposit_witness = deposit_tree.witness(); else deposit_witness.append(deposited.commitments[i]);
    }
    ZCNoteDecryption decryptor(keys.sprout.receiving_key());
    const libzcash::SproutNotePlaintext plaintext = libzcash::SproutNotePlaintext::decrypt(decryptor,
        deposited.ciphertexts[0], deposited.ephemeralKey, deposited.h_sig(*pzcashParams, deposit.block.vtx[1].joinSplitPubKey), 0);
    const libzcash::SproutNote deposited_note = plaintext.note(keys.sprout.address());
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> duplicate_outputs;
    inputs[0] = libzcash::JSInput(deposit_witness, deposited_note, keys.sprout);

    CBlock duplicate = spend.block;
    CMutableTransaction dup(duplicate.vtx[1]);
    if (dup.vJoinSplit.size() < 2) throw WireError("generated interstitial JoinSplits are absent");
    dup.vJoinSplit[1] = JSDescription(false, *pzcashParams, dup.joinSplitPubKey, deposit_tree.root(),
        inputs, duplicate_outputs, 0, deposited_note.value());
    SignJoinSplit(dup, keys.spend_secret, 102, consensus);
    duplicate.vtx[1] = CTransaction(dup);
    Solve(duplicate, consensus, seed ^ 0x1004U);
    EmitControl(profile, parameters, output, "duplicate-sprout-nullifier", 101, ParseBlock(duplicate), "duplicate_nullifier", boost::none);

    SproutMerkleTree foreign_tree;
    foreign_tree.append(deposited_note.cm());
    const SproutWitness foreign_witness = foreign_tree.witness();
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> foreign_inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> foreign_outputs;
    foreign_inputs[0] = libzcash::JSInput(foreign_witness, deposited_note, keys.sprout);
    foreign_outputs[0] = libzcash::JSOutput(keys.sprout.address(), deposited_note.value());
    CBlock foreign = spend.block;
    CMutableTransaction unknown(foreign.vtx[1]);
    unknown.vJoinSplit.clear();
    unknown.vout.clear();
    unknown.vJoinSplit.emplace_back(false, *pzcashParams, unknown.joinSplitPubKey, foreign_tree.root(),
        foreign_inputs, foreign_outputs, 0, 0);
    SignJoinSplit(unknown, keys.spend_secret, 102, consensus);
    foreign.vtx[1] = CTransaction(unknown);
    Solve(foreign, consensus, seed ^ 0x1005U);
    EmitControl(profile, parameters, output, "unknown-sprout-anchor", 101, ParseBlock(foreign), "unknown_anchor", 8);
}

} // namespace legacy_generator

static void GenerateLegacy(const historical_eras::Profile& profile, Parameters& parameters,
                           const std::string& output_name, uint32_t target, uint64_t seed) {
    using namespace legacy_generator;
    const uint32_t sapling = ActivationHeight(profile, "sapling");
    const uint32_t overwinter = ActivationHeight(profile, "overwinter");
    const uint32_t last = target < sapling ? target : sapling - 1;
    const boost::filesystem::path output(output_name);
    if (boost::filesystem::exists(output) && !boost::filesystem::is_empty(output)) throw WireError("legacy generator output must be fresh");
    boost::filesystem::create_directories(output / "blocks");
    boost::filesystem::create_directories(output / "controls");
    WriteText(output / "prefix.index.jsonl", "");
    WriteText(output / "controls.index.jsonl", "");
    Keys keys(seed);
    std::vector<Prefix> prefix;
    {
        OracleState state(profile, parameters, (output / ".legacy-state").string());
        const ParsedBlock genesis = ParseBlock(parameters.chainparams().GenesisBlock());
        WriteFile(output / RelativeBlock(0), genesis.raw);
        prefix.push_back({0, genesis.block.GetHash().GetHex(), genesis.raw_sha256});
        WritePrefixRow(output, prefix.back());
        SproutMerkleTree deposit_tree;
        SproutWitness deposit_witness;
        libzcash::SproutNote deposit_note;
        bool have_deposit = false;
        const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
        const uint32_t maturity = static_cast<uint32_t>(Natural(Field(profile.Subsidy(), "coinbaseMaturity"),
            "coinbaseMaturity", UINT32_MAX));
        for (uint32_t height = 1; height <= last; ++height) {
            std::vector<CTransaction> transactions;
            if (height == 101) {
                const ParsedBlock coinbase = ReadBlock(output, 1);
                if (coinbase.block.vtx.empty() || coinbase.block.vtx[0].vout.empty()) throw WireError("fixture coinbase unavailable for PHGR deposit");
                const CAmount value = coinbase.block.vtx[0].vout[0].nValue;
                const CAmount note_value = std::min<CAmount>(value / 4, 5 * COIN);
                if (note_value <= 0) throw WireError("fixture coinbase cannot fund PHGR deposit");
                transactions.push_back(Deposit(keys, height, consensus, COutPoint(coinbase.block.vtx[0].GetHash(), 0), value, note_value));
            } else if (height == 102) {
                if (!have_deposit) throw WireError("PHGR spend lacks generated deposit");
                const SproutSpend spend = MultiJoinSplitSpend(keys, height, consensus, deposit_note, deposit_witness, deposit_tree);
                transactions.push_back(spend.transaction);
            } else if (height == overwinter && height >= 4 + maturity) {
                const ParsedBlock coinbase = ReadBlock(output, 4);
                if (coinbase.block.vtx.empty() || coinbase.block.vtx[0].vout.empty())
                    throw WireError("fixture coinbase unavailable for Overwinter transaction");
                transactions.push_back(ContextualTransparent(keys, consensus, height,
                    COutPoint(coinbase.block.vtx[0].GetHash(), 0), coinbase.block.vtx[0].vout[0].nValue));
                transactions.push_back(OverwinterMultiJoinSplit(keys, height, consensus));
            }
            CBlock block = NewBlock(parameters, keys.Script(), transactions, seed ^ (uint64_t(height) << 17));
            const ParsedBlock parsed = ParseBlock(block);
            WriteFile(output / RelativeBlock(height), parsed.raw);
            UniValue result = state.Validate(LegacyRequest(parsed, true));
            result.pushKV("candidateHeight", Number(height));
            result.pushKV("rawSha256", parsed.raw_sha256);
            AppendLine(output / "generation-attempts.jsonl", result);
            RequireAccepted(result, "generated legacy history");
            prefix.push_back({height, parsed.block.GetHash().GetHex(), parsed.raw_sha256});
            WritePrefixRow(output, prefix.back());
            if (height == 101) {
                if (parsed.block.vtx.size() < 2 || parsed.block.vtx[1].vJoinSplit.size() != 1) throw WireError("PHGR deposit transaction shape changed");
                const JSDescription& js = parsed.block.vtx[1].vJoinSplit[0];
                for (size_t i = 0; i < js.commitments.size(); ++i) {
                    deposit_tree.append(js.commitments[i]);
                    if (i == 0) deposit_witness = deposit_tree.witness(); else deposit_witness.append(js.commitments[i]);
                }
                ZCNoteDecryption decryptor(keys.sprout.receiving_key());
                const libzcash::SproutNotePlaintext plaintext = libzcash::SproutNotePlaintext::decrypt(decryptor,
                    js.ciphertexts[0], js.ephemeralKey, js.h_sig(*pzcashParams, parsed.block.vtx[1].joinSplitPubKey), 0);
                deposit_note = plaintext.note(keys.sprout.address());
                if (deposit_tree.root() != pcoinsTip->GetBestAnchor(SPROUT)) throw WireError("source Sprout frontier disagrees with PHGR witness");
                have_deposit = true;
            }
        }
    }
    boost::filesystem::remove_all(output / ".legacy-state");
    GenerateControls(profile, parameters, output, seed, keys, last);
    boost::filesystem::remove_all(output / ".legacy-control-state");
    WriteManifest(profile, output, last, seed, keys, kSourcePin);
}

#endif
