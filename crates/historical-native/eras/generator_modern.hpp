#ifndef ZPOON_HISTORICAL_ERAS_GENERATOR_MODERN_HPP
#define ZPOON_HISTORICAL_ERAS_GENERATOR_MODERN_HPP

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
#include "consensus/funding.h"

#include "keystore.h"
#include "miner.h"
#include "rust/ed25519.h"
#include "script/standard.h"
#include "script/sign.h"
#include "transaction_builder.h"
#include "zcash/NoteEncryption.hpp"
#include "utiltime.h"
#include <pthread.h>

// This SDK header defines non-inline symbols also used by zcashd's miner.
namespace {
#include "pow/tromp/equi_miner.h"
}

// Included by the 4.1.1 adapter after its state-owning declarations.  The
// generator deliberately uses CreateNewBlock, TransactionBuilder, and the
// pinned oracle instead of emulating any consensus rule.
namespace modern_generator {

struct Prefix {
    uint32_t height;
    std::string hash;
    std::string sha;
};

struct OwnedSapling {
    boost::optional<libzcash::SaplingNote> note;
    SaplingWitness witness;
};

struct Keys {
    CKey transparent;
    CBasicKeyStore store;
    libzcash::SproutSpendingKey sprout;
    libzcash::SaplingSpendingKey sapling;
    libzcash::SaplingExpandedSpendingKey sapling_expanded;
    libzcash::SaplingPaymentAddress sapling_address;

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
        sapling = libzcash::SaplingSpendingKey(Derive(seed, "historical-fixture-v2:sapling"));
        sapling_expanded = sapling.expanded_spending_key();
        sapling_address = sapling.default_address();
    }

    CScript Script() const { return GetScriptForDestination(transparent.GetPubKey().GetID()); }
    CTxDestination Destination() const { return transparent.GetPubKey().GetID(); }
};

struct GrothFixture {
    CTransaction transaction;
    Ed25519SigningKey signing_key;
};

static uint32_t ActivationHeight(const Profile& profile, const char* name) {
    const UniValue& item = Field(profile.Activations(), name);
    if (item.isNull()) throw WireError(std::string("generator requires activation: ") + name);
    return static_cast<uint32_t>(Natural(item, name, UINT32_MAX));
}

static std::string RelativeBlock(uint32_t height) {
    char name[32];
    std::snprintf(name, sizeof(name), "blocks/%010u.raw", height);
    return name;
}

static std::string RelativeControl(const std::string& name) { return std::string("controls/") + name + ".raw"; }

static void AppendLine(const boost::filesystem::path& path, const UniValue& value) {
    std::ofstream out(path.string(), std::ios::out | std::ios::app | std::ios::binary);
    if (!out) throw WireError("could not open corpus index for append");
    out << value.write() << '\n';
    if (!out) throw WireError("could not append corpus index");
}

static ParsedBlock ReadBlock(const boost::filesystem::path& output, uint32_t height) {
    const std::vector<unsigned char> raw = ReadBytes(output / RelativeBlock(height));
    UniValue encoded(Hex(raw));
    return ParseBlock(encoded);
}

struct TrompSolver : equi {
    TrompSolver() : equi(1) { blake_ctx = nullptr; }
    ~TrompSolver() { pthread_barrier_destroy(&barry); }

    template<typename Valid>
    void Solve(const eh_HashState& state, const Valid& valid) {
        if (blake_ctx) blake2b_free(blake_ctx);
        setstate(state.inner.get());
        xfull = bfull = hfull = 0;
        digit0(0);
        for (u32 round = 1; round < WK; ++round) {
            if (round & 1) digitodd(round, 0);
            else digiteven(round, 0);
        }
        digitK(0);
        for (u32 i = 0; i < std::min<u32>(nsols, MAXSOLS); ++i) {
            if (valid(GetMinimalFromIndices(std::vector<eh_index>(sols[i], sols[i] + PROOFSIZE), DIGITBITS)))
                return;
        }
    }
};

static void Solve(CBlock& block, const Consensus::Params& consensus, uint64_t seed) {
    block.hashMerkleRoot = block.BuildMerkleTree();
    MineEquihashHeader<eh_HashState>(block, consensus, seed,
        [](eh_HashState& state, const unsigned char* bytes, size_t count) { state.Update(bytes, count); },
        [](const Consensus::Params& params, eh_HashState& state, const auto& valid, const auto& cancelled) {
            if (params.nEquihashN == WN && params.nEquihashK == WK) {
                // One pinned source solver per nonce worker, reused across attempts.
                static thread_local TrompSolver solver;
                solver.Solve(state, valid);
            } else {
                SourceEquihashSolver{}(params, state, valid, cancelled);
            }
        });
}

static MinerAddress Miner(const Keys& keys, bool shielded) {
    if (shielded) return MinerAddress(keys.sapling_address);
    boost::shared_ptr<CReserveScript> reserve(new CReserveScript());
    reserve->reserveScript = keys.Script();
    return MinerAddress(reserve);
}

static CBlock NewBlock(Parameters& parameters, const Keys& keys, bool shielded_coinbase,
                       const std::vector<CTransaction>& transactions, uint64_t seed) {
    const CChainParams& params = parameters.chainparams();
    std::unique_ptr<CBlockTemplate> tmpl(CreateNewBlock(params, Miner(keys, shielded_coinbase)));
    if (!tmpl) throw WireError("source miner did not create a block template");
    CBlock block = tmpl->block;
    CBlockIndex* parent = chainActive.Tip();
    if (parent == NULL) throw WireError("source chain has no active tip");
    const Consensus::Params& consensus = params.GetConsensus();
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
    const uint256 active = pcoinsTip->GetBestAnchor(SAPLING);
    if (!pcoinsTip->GetSaplingAnchorAt(active, sapling)) throw WireError("source state lacks active Sapling frontier");
    for (const CTransaction& tx : block.vtx) for (const OutputDescription& output : tx.vShieldedOutput) sapling.append(output.cmu);
    if (!consensus.NetworkUpgradeActive(height, Consensus::UPGRADE_HEARTWOOD)) block.hashLightClientRoot = sapling.root();
    Solve(block, consensus, seed);
    return block;
}

static void RequireAccepted(const OracleState::Validation& result, const char* context) {
    if (!result.accepted) throw WireError(std::string(context) + ": source rejected generated block: " + result.code);
}

static void SignJoinSplit(CMutableTransaction& tx, const Ed25519SigningKey& secret, uint32_t height,
                          const Consensus::Params& consensus) {
    CScript empty;
    const uint256 sighash = SignatureHash(empty, CTransaction(tx), NOT_AN_INPUT, SIGHASH_ALL, 0,
        CurrentEpochBranchId(static_cast<int>(height), consensus));
    if (!ed25519_sign(&secret, sighash.begin(), 32, &tx.joinSplitSig)) throw WireError("could not sign source JoinSplit");
}

static constexpr uint32_t kNu5BranchId = 0xc2d6d0b4U;
static constexpr uint32_t kNu6BranchId = 0xc8e71055U;

static void SignJoinSplitForBranch(CMutableTransaction& tx, const Ed25519SigningKey& secret,
                                   uint32_t branch_id) {
    CScript empty;
    const uint256 sighash = SignatureHash(empty, CTransaction(tx), NOT_AN_INPUT, SIGHASH_ALL, 0, branch_id);
    if (!ed25519_sign(&secret, sighash.begin(), 32, &tx.joinSplitSig))
        throw WireError("could not sign JoinSplit for explicit branch");
}

static GrothFixture ZeroGroth(const Keys& keys, uint32_t height, const Consensus::Params& consensus) {
    CMutableTransaction tx = CreateNewContextualCMutableTransaction(consensus, static_cast<int>(height));
    Ed25519SigningKey secret;
    ed25519_generate_keypair(&secret, &tx.joinSplitPubKey);
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> outputs;
    outputs[0] = libzcash::JSOutput(keys.sprout.address(), 0);
    tx.vJoinSplit.emplace_back(tx.joinSplitPubKey, SproutMerkleTree().root(), inputs, outputs, 0, 0);
    SignJoinSplit(tx, secret, height, consensus);
    return {CTransaction(tx), secret};
}

static CTransaction Zip215WeakGroth(const Keys& keys, uint32_t height, const Consensus::Params& consensus) {
    CMutableTransaction tx = CreateNewContextualCMutableTransaction(consensus, static_cast<int>(height));
    Ed25519VerificationKey identity = {{0}};
    identity.bytes[0] = 1;
    tx.joinSplitPubKey = identity;
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> outputs;
    outputs[0] = libzcash::JSOutput(keys.sprout.address(), 0);
    tx.vJoinSplit.emplace_back(tx.joinSplitPubKey, SproutMerkleTree().root(), inputs, outputs, 0, 0);
    std::memset(tx.joinSplitSig.bytes, 0, sizeof(tx.joinSplitSig.bytes));
    tx.joinSplitSig.bytes[0] = 1;
    return CTransaction(tx);
}


static void SignTransparent(CMutableTransaction& tx, CBasicKeyStore& store, const CScript& script,
                            CAmount amount, uint32_t height, const Consensus::Params& consensus) {
    CTransaction current(tx);
    SignatureData signature;
    if (!ProduceSignature(TransactionSignatureCreator(&store, &current, 0, amount, SIGHASH_ALL), script, signature,
            CurrentEpochBranchId(static_cast<int>(height), consensus)))
        throw WireError("could not sign source transparent control");
    UpdateTransaction(tx, 0, signature);
}

static CTransaction TransparentToSapling(Keys& keys, uint32_t height, const Consensus::Params& consensus,
                                         const COutPoint& coin, CAmount value) {
    const CAmount sent = std::max<CAmount>(1, value / 4);
    TransactionBuilder builder(consensus, static_cast<int>(height), &keys.store);
    builder.SetFee(0);
    builder.AddTransparentInput(coin, keys.Script(), value);
    builder.AddSaplingOutput(keys.sapling_expanded.ovk, keys.sapling_address, sent);
    CTxDestination destination = keys.Destination();
    builder.SendChangeTo(destination);
    return builder.Build().GetTxOrThrow();
}

static CTransaction SaplingSpend(const Keys& keys, uint32_t height, const Consensus::Params& consensus,
                                 const OwnedSapling& owned) {
    if (!owned.note) throw WireError("Sapling spend has no owned note");
    TransactionBuilder builder(consensus, static_cast<int>(height));
    builder.SetFee(0);
    builder.AddSaplingSpend(keys.sapling_expanded, *owned.note, owned.witness.root(), owned.witness);
    builder.AddSaplingOutput(keys.sapling_expanded.ovk, keys.sapling_address, owned.note->value());
    return builder.Build().GetTxOrThrow();
}

static OwnedSapling RecoverOwned(const Keys& keys, const Consensus::Params& consensus, uint32_t height,
                                 const CBlock& block) {
    SaplingMerkleTree tree;
    const uint256 active = pcoinsTip->GetBestAnchor(SAPLING);
    if (!pcoinsTip->GetSaplingAnchorAt(active, tree)) throw WireError("source state lacks Sapling witness tree");
    OwnedSapling owned;
    const libzcash::SaplingIncomingViewingKey ivk = keys.sapling.full_viewing_key().in_viewing_key();
    for (const CTransaction& tx : block.vtx) {
        for (const OutputDescription& output : tx.vShieldedOutput) {
            tree.append(output.cmu);
            const boost::optional<libzcash::SaplingNotePlaintext> plaintext = libzcash::SaplingNotePlaintext::decrypt(
                consensus, static_cast<int>(height), output.encCiphertext, ivk, output.ephemeralKey, output.cmu);
            if (!owned.note && plaintext) {
                const boost::optional<libzcash::SaplingNote> note = plaintext->note(ivk);
                if (note) {
                    owned.note = *note;
                    owned.witness = tree.witness();
                }
            } else if (owned.note) {
                owned.witness.append(output.cmu);
            }
        }
    }
    return owned;
}

struct OwnedSprout {
    boost::optional<libzcash::SproutNote> note;
    SproutWitness witness;
};

struct SproutWithdrawal {
    CTransaction transaction;
    Ed25519SigningKey signing_key;
};

static SproutMerkleTree ActiveSproutTree() {
    SproutMerkleTree tree;
    const uint256 anchor = pcoinsTip->GetBestAnchor(SPROUT);
    if (!pcoinsTip->GetSproutAnchorAt(anchor, tree))
        throw WireError("source state lacks active Sprout frontier");
    return tree;
}

static constexpr CAmount kFundedSproutFee = 10000;

static CTransaction FundedSproutDeposit(Keys& keys, uint32_t height, const Consensus::Params& consensus,
                                        const COutPoint& coin, CAmount value,
                                        const SproutMerkleTree& prior_tree) {
    if (value <= kFundedSproutFee) throw WireError("funded Sprout coinbase cannot pay the deposit fee");
    const CAmount deposit = value - kFundedSproutFee;
    CMutableTransaction tx;
    tx.fOverwintered = true;
    tx.nVersion = SAPLING_TX_VERSION;
    tx.nVersionGroupId = SAPLING_VERSION_GROUP_ID;
    tx.nExpiryHeight = height;
    tx.vin.emplace_back(coin);
    Ed25519SigningKey signing_key;
    ed25519_generate_keypair(&signing_key, &tx.joinSplitPubKey);
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> outputs;
    outputs[0] = libzcash::JSOutput(keys.sprout.address(), deposit);
    tx.vJoinSplit.emplace_back(tx.joinSplitPubKey, prior_tree.root(), inputs, outputs, deposit, 0);
    SignJoinSplit(tx, signing_key, height, consensus);
    SignTransparent(tx, keys.store, keys.Script(), value, height, consensus);
    if (!tx.vout.empty()) throw WireError("funded Sprout deposit unexpectedly has transparent change");
    return CTransaction(tx);
}

static OwnedSprout RecoverFundedSprout(const Keys& keys, const CTransaction& deposit,
                                       SproutMerkleTree prior_tree) {
    if (deposit.vJoinSplit.size() != 1)
        throw WireError("funded Sprout deposit has unexpected JoinSplit count");
    const JSDescription& joinsplit = deposit.vJoinSplit[0];
    if (joinsplit.anchor != prior_tree.root())
        throw WireError("funded Sprout deposit anchor does not bind accepted frontier");
    ZCNoteDecryption decryptor(keys.sprout.receiving_key());
    const libzcash::SproutNotePlaintext plaintext = libzcash::SproutNotePlaintext::decrypt(decryptor,
        joinsplit.ciphertexts[0], joinsplit.ephemeralKey,
        joinsplit.h_sig(deposit.joinSplitPubKey), 0);
    OwnedSprout owned;
    owned.note = plaintext.note(keys.sprout.address());
    if (owned.note->cm() != joinsplit.commitments[0])
        throw WireError("funded Sprout deposit decryption does not match its commitment");
    for (size_t i = 0; i < joinsplit.commitments.size(); ++i) {
        prior_tree.append(joinsplit.commitments[i]);
        if (i == 0) owned.witness = prior_tree.witness();
        else owned.witness.append(joinsplit.commitments[i]);
    }
    return owned;
}

static SproutWithdrawal BuildSproutWithdrawal(const Keys& keys, uint32_t height,
                                              const libzcash::SproutNote& note,
                                              const SproutWitness& witness, uint32_t branch_id) {
    // The pre-NU5 SDK produces the real Sprout proof and ciphertexts; the
    // authorization commits to the published branch at the withdrawal height.
    if (note.value() <= static_cast<uint64_t>(kFundedSproutFee))
        throw WireError("funded Sprout note cannot pay the fixed withdrawal fee");
    CMutableTransaction tx;
    tx.fOverwintered = true;
    tx.nVersion = SAPLING_TX_VERSION;
    tx.nVersionGroupId = SAPLING_VERSION_GROUP_ID;
    tx.nExpiryHeight = height;
    Ed25519SigningKey signing_key;
    ed25519_generate_keypair(&signing_key, &tx.joinSplitPubKey);
    std::array<libzcash::JSInput, ZC_NUM_JS_INPUTS> inputs;
    std::array<libzcash::JSOutput, ZC_NUM_JS_OUTPUTS> outputs;
    inputs[0] = libzcash::JSInput(witness, note, keys.sprout);
    tx.vout.emplace_back(static_cast<CAmount>(note.value()) - kFundedSproutFee, keys.Script());
    tx.vJoinSplit.emplace_back(tx.joinSplitPubKey, witness.root(), inputs, outputs, 0, note.value());
    SignJoinSplitForBranch(tx, signing_key, branch_id);
    return {CTransaction(tx), signing_key};
}

static std::string TransactionHex(const CTransaction& transaction) {
    CDataStream encoded(SER_NETWORK, PROTOCOL_VERSION);
    encoded << transaction;
    return Hex(std::vector<unsigned char>(encoded.begin(), encoded.end()));
}

static void WriteSproutWithdrawals(const boost::filesystem::path& output, const Keys& keys,
                                   uint32_t candidate_height, uint32_t branch_id, const OwnedSprout& owned) {
    if (!owned.note) throw WireError("funded Sprout withdrawal has no recovered note");
    SproutMerkleTree known_tree;
    if (!pcoinsTip->GetSproutAnchorAt(owned.witness.root(), known_tree))
        throw WireError("funded Sprout anchor did not survive the Canopy handoff");
    const SproutWithdrawal good = BuildSproutWithdrawal(keys, candidate_height, *owned.note, owned.witness, branch_id);

    CMutableTransaction malformed(good.transaction);
    libzcash::GrothProof* malformed_proof = boost::get<libzcash::GrothProof>(&malformed.vJoinSplit[0].proof);
    if (malformed_proof == NULL || malformed_proof->size() < 32)
        throw WireError("funded Sprout withdrawal does not retain a Groth16 proof");
    std::fill(malformed_proof->begin(), malformed_proof->begin() + 32, 0xff);
    SignJoinSplitForBranch(malformed, good.signing_key, branch_id);

    SproutMerkleTree alternate_tree;
    alternate_tree.append(owned.note->cm());
    const SproutWitness alternate_witness = alternate_tree.witness();
    if (pcoinsTip->GetSproutAnchorAt(alternate_witness.root(), known_tree))
        throw WireError("alternate Sprout anchor unexpectedly belongs to accepted history");
    const SproutWithdrawal wrong_anchor =
        BuildSproutWithdrawal(keys, candidate_height, *owned.note, alternate_witness, branch_id);

    CMutableTransaction bad_authorization(good.transaction);
    bad_authorization.joinSplitSig.bytes[0] ^= 1;
    const SproutWithdrawal repeated =
        BuildSproutWithdrawal(keys, candidate_height, *owned.note, owned.witness, branch_id);
    if (repeated.transaction.GetHash() == good.transaction.GetHash() ||
        repeated.transaction.vJoinSplit[0].nullifiers[0] != good.transaction.vJoinSplit[0].nullifiers[0])
        throw WireError("duplicate Sprout withdrawal did not independently spend the same note");

    UniValue rows(UniValue::VOBJ);
    rows.pushKV("good", TransactionHex(good.transaction));
    rows.pushKV("malformed", TransactionHex(CTransaction(malformed)));
    rows.pushKV("wrongAnchor", TransactionHex(wrong_anchor.transaction));
    rows.pushKV("badAuthorization", TransactionHex(CTransaction(bad_authorization)));
    rows.pushKV("repeatedNullifier", TransactionHex(repeated.transaction));
    if (branch_id == kNu6BranchId) {
        CMutableTransaction old_branch(good.transaction);
        SignJoinSplitForBranch(old_branch, good.signing_key, kNu5BranchId);
        rows.pushKV("oldBranchAuthorization", TransactionHex(CTransaction(old_branch)));
    }
    WriteText(output / "sprout-withdrawals.json", rows.write());
}


static void WritePrefixRow(const boost::filesystem::path& output, const Prefix& row) {
    UniValue item(UniValue::VOBJ);
    item.pushKV("height", Number(row.height));
    item.pushKV("blockHash", row.hash);
    item.pushKV("rawSha256", row.sha);
    item.pushKV("path", RelativeBlock(row.height));
    AppendLine(output / "prefix.index.jsonl", item);
}

static std::vector<Prefix> ReadPrefix(const boost::filesystem::path& output) {
    std::ifstream input((output / "prefix.index.jsonl").string(), std::ios::binary);
    if (!input) throw WireError("modern generation requires a legacy prefix index");
    std::vector<Prefix> result;
    std::string line;
    uint32_t expected = 0;
    while (std::getline(input, line)) {
        if (line.empty()) continue;
        UniValue row;
        if (!row.read(line) || !row.isObject()) throw WireError("legacy prefix index has invalid JSON");
        RequireKeys(row, {"blockHash", "height", "path", "rawSha256"});
        const uint32_t height = static_cast<uint32_t>(Natural(Field(row, "height"), "height", UINT32_MAX));
        if (height != expected++ || String(Field(row, "path"), "path") != RelativeBlock(height)) throw WireError("legacy prefix index is not canonical");
        const ParsedBlock parsed = ReadBlock(output, height);
        if (parsed.block.GetHash().GetHex() != String(Field(row, "blockHash"), "blockHash") ||
            parsed.raw_sha256 != String(Field(row, "rawSha256"), "rawSha256")) throw WireError("legacy prefix index does not bind raw block");
        result.push_back({height, parsed.block.GetHash().GetHex(), parsed.raw_sha256});
    }
    if (result.empty() || result.front().height != 0) throw WireError("legacy prefix omits genesis");
    return result;
}

static std::vector<std::string> ReadControlLines(const boost::filesystem::path& output) {
    std::ifstream input((output / "controls.index.jsonl").string(), std::ios::binary);
    if (!input) throw WireError("legacy controls index is absent");
    std::vector<std::string> rows;
    std::string line;
    while (std::getline(input, line)) if (!line.empty()) rows.push_back(line);
    return rows;
}

static std::vector<uint32_t> Selected(const Profile& profile, uint32_t last) {
    std::set<uint32_t> heights;
    heights.insert(0);
    for (const char* era : {"overwinter", "sapling", "blossom", "heartwood", "canopy"}) {
        const uint32_t activation = ActivationHeight(profile, era);
        for (int offset = -1; offset <= 1; ++offset) {
            const int candidate = static_cast<int>(activation) + offset;
            if (candidate >= 0 && static_cast<uint32_t>(candidate) <= last) heights.insert(static_cast<uint32_t>(candidate));
        }
    }
    return std::vector<uint32_t>(heights.begin(), heights.end());
}

static void WriteManifest(const Profile& profile, const boost::filesystem::path& output, uint32_t last,
                          uint64_t seed, const Keys& keys) {
    UniValue manifest(UniValue::VOBJ);
    manifest.pushKV("schemaVersion", Number(2));
    manifest.pushKV("profileId", profile.id);
    manifest.pushKV("profileSha256", profile.sha256);
    manifest.pushKV("sourcePin", kSourcePin);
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
    CDataStream sapling(SER_NETWORK, PROTOCOL_VERSION); sapling << keys.sapling_address;
    public_keys.pushKV("saplingAddress", HexStr(sapling.begin(), sapling.end()));
    CDataStream sprout(SER_NETWORK, PROTOCOL_VERSION); sprout << keys.sprout.address();
    public_keys.pushKV("sproutAddress", HexStr(sprout.begin(), sprout.end()));
    UniValue generation(UniValue::VOBJ);
    generation.pushKV("lane", "generator");
    generation.pushKV("keyDerivation", "historical-fixture-v2");
    generation.pushKV("legacySourcePin", "0512e9eb00f97172346e0fac854625d59771e4f7");
    generation.pushKV("modernSourcePin", kSourcePin);
    generation.pushKV("seed", Number(seed));
    generation.pushKV("publicFixtureKeys", public_keys);
    generation.pushKV("replay", "legacy raw prefix was source-replayed before extension");
    manifest.pushKV("generation", generation);
    UniValue fuzz(UniValue::VARR);
    const uint32_t overwinter = ActivationHeight(profile, "overwinter");
    const uint32_t sapling_height = ActivationHeight(profile, "sapling");
    const uint32_t blossom = ActivationHeight(profile, "blossom");
    const uint32_t heartwood = ActivationHeight(profile, "heartwood");
    const uint32_t canopy = ActivationHeight(profile, "canopy");
    const std::array<std::pair<uint32_t, const char*>, 6> samples = {{
        {overwinter > 1 ? overwinter - 1 : 1, "sprout"}, {overwinter, "overwinter"},
        {sapling_height, "sapling"}, {blossom, "blossom"}, {heartwood, "heartwood"}, {canopy, "canopy"}
    }};
    for (const auto& sample : samples) {
        if (sample.first == 0 || sample.first > last) throw WireError("generation stopped before required fuzz-era seed");
        UniValue item(UniValue::VOBJ); item.pushKV("height", Number(sample.first)); item.pushKV("era", sample.second); fuzz.push_back(item);
    }
    UniValue coverage(UniValue::VOBJ); coverage.pushKV("fuzzSeeds", fuzz); manifest.pushKV("coverage", coverage);
    WriteText(output / "manifest.json", manifest.write());
}

struct Control {
    std::string name;
    uint32_t parent_height;
    ParsedBlock block;
    std::string target;
    boost::optional<uint32_t> native_kind;
};

static void EmitControl(const Profile& profile, Parameters& parameters, const boost::filesystem::path& output,
                        const Control& control) {
    const boost::filesystem::path state_dir = output / ".modern-control-state" / control.name;
    OracleState::Validation result;
    {
        OracleState probe(profile, parameters, state_dir.string());
        for (uint32_t height = 1; height <= control.parent_height; ++height) {
            const OracleState::Validation replay = probe.Validate(ReadBlock(output, height), true);
            RequireAccepted(replay, "control parent replay");
        }
        result = probe.Validate(control.block, false);
        if (result.accepted || result.operational) throw WireError("control was not source-rejected: " + control.name + " (" + result.code + ")");
    }
    boost::filesystem::remove_all(state_dir);
    WriteFile(output / RelativeControl(control.name), control.block.raw);
    UniValue row(UniValue::VOBJ);
    row.pushKV("name", control.name);
    row.pushKV("parentHeight", Number(control.parent_height));
    row.pushKV("parentHash", ReadBlock(output, control.parent_height).block.GetHash().GetHex());
    row.pushKV("rawSha256", control.block.raw_sha256);
    row.pushKV("path", RelativeControl(control.name));
    row.pushKV("target", control.target);
    row.pushKV("sourceCode", result.code);
    row.pushKV("sourceStage", result.stage);
    row.pushKV("targetedNativeKind", control.native_kind ? Number(*control.native_kind) : UniValue());
    AppendLine(output / "controls.index.jsonl", row);
}

static CBlock CoinbaseVariant(const CBlock& original, const Keys& keys, uint32_t height,
                              const Consensus::Params& consensus, const uint256& ovk,
                              libzcash::Zip212Enabled zip212, bool corrupt_first_shielded_funding = false) {
    CBlock block = original;
    CMutableTransaction coinbase(block.vtx.at(0));
    if (coinbase.valueBalance >= 0) throw WireError("expected source-created shielded coinbase");
    void* context = librustzcash_sapling_proving_ctx_init();
    if (context == NULL) throw WireError("could not create source Sapling proving context");
    try {
        const std::set<Consensus::FundingStreamElement> streams = Consensus::GetActiveFundingStreamElements(
            static_cast<int>(height), GetBlockSubsidy(static_cast<int>(height), consensus), consensus);
        std::array<unsigned char, ZC_MEMO_SIZE> memo = {{0xF6}};
        CAmount shielded_funding = 0;
        bool corrupted = false;
        coinbase.vShieldedOutput.clear();
        for (const Consensus::FundingStreamElement& element : streams) {
            const libzcash::SaplingPaymentAddress* recipient =
                boost::get<libzcash::SaplingPaymentAddress>(&element.first);
            if (recipient == NULL) continue;
            libzcash::SaplingPaymentAddress address = *recipient;
            if (corrupt_first_shielded_funding && !corrupted) {
                address = keys.sapling_address;
                corrupted = true;
            }
            OutputDescriptionInfo funding_output(uint256(), libzcash::SaplingNote(address, element.second, zip212), memo);
            const boost::optional<OutputDescription> description = funding_output.Build(context);
            if (!description) throw WireError("could not rebuild source shielded funding output");
            coinbase.vShieldedOutput.push_back(*description);
            shielded_funding += element.second;
        }
        if (corrupt_first_shielded_funding && !corrupted)
            throw WireError("Canopy fixture has no shielded funding recipient");
        const CAmount miner_value = -coinbase.valueBalance - shielded_funding;
        if (miner_value <= 0) throw WireError("source shielded coinbase has no miner value");
        OutputDescriptionInfo miner_output(ovk, libzcash::SaplingNote(keys.sapling_address, miner_value, zip212), memo);
        const boost::optional<OutputDescription> description = miner_output.Build(context);
        if (!description) throw WireError("could not rebuild source shielded miner output");
        coinbase.vShieldedOutput.push_back(*description);
        CScript empty;
        const uint256 sighash = SignatureHash(empty, CTransaction(coinbase), NOT_AN_INPUT, SIGHASH_ALL, 0,
            CurrentEpochBranchId(static_cast<int>(height), consensus));
        if (!librustzcash_sapling_binding_sig(context, coinbase.valueBalance, sighash.begin(), coinbase.bindingSig.data()))
            throw WireError("could not bind source shielded coinbase variant");
    } catch (...) {
        librustzcash_sapling_proving_ctx_free(context);
        throw;
    }
    librustzcash_sapling_proving_ctx_free(context);
    block.vtx[0] = CTransaction(coinbase);
    return block;
}

static void GenerateControls(const Profile& profile, Parameters& parameters, const boost::filesystem::path& output,
                             uint64_t seed, const GrothFixture& groth, uint32_t overwinter, uint32_t sapling,
                             uint32_t blossom, uint32_t heartwood, uint32_t canopy, uint32_t sapling_spend_height) {
    const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
    Keys control_keys(seed);
    std::vector<Control> controls;
    const uint32_t groth_height = sapling;
    CBlock bad_groth = ReadBlock(output, groth_height).block;
    size_t groth_tx = SIZE_MAX;
    for (size_t i = 1; i < bad_groth.vtx.size(); ++i) if (!bad_groth.vtx[i].vJoinSplit.empty()) { groth_tx = i; break; }
    if (groth_tx == SIZE_MAX) throw WireError("Sapling activation lacks retained Groth JoinSplit");
    CMutableTransaction malformed_groth(bad_groth.vtx[groth_tx]);
    libzcash::GrothProof* proof = boost::get<libzcash::GrothProof>(&malformed_groth.vJoinSplit[0].proof);
    if (proof == NULL) throw WireError("retained Sapling JoinSplit is not Groth16");
    (*proof)[0] ^= 1;
    SignJoinSplit(malformed_groth, groth.signing_key, groth_height, consensus);
    bad_groth.vtx[groth_tx] = CTransaction(malformed_groth);
    Solve(bad_groth, consensus, seed ^ 0x2001U);
    controls.push_back({"malformed-sprout-groth16", groth_height - 1, ParseBlock(bad_groth), "sprout_groth16", 5});

    CBlock bad_js = ReadBlock(output, groth_height).block;
    CMutableTransaction signature(bad_js.vtx[groth_tx]);
    signature.joinSplitSig.bytes[0] ^= 1;
    bad_js.vtx[groth_tx] = CTransaction(signature);
    Solve(bad_js, consensus, seed ^ 0x2002U);
    controls.push_back({"bad-groth-joinsplit-signature", groth_height - 1, ParseBlock(bad_js), "joinsplit_signature", 2});

    if (overwinter > 5 && overwinter + 1 < sapling) {
        const auto contextual = [&](uint32_t height, uint32_t coin_height, bool wrong_branch, bool expired,
                                    const char* name, const char* target, uint64_t nonce) {
            const ParsedBlock coinbase = ReadBlock(output, coin_height);
            if (coinbase.block.vtx.empty() || coinbase.block.vtx[0].vout.empty())
                throw WireError("control coinbase is absent");
            CMutableTransaction tx = CreateNewContextualCMutableTransaction(consensus, overwinter);
            tx.vin.emplace_back(COutPoint(coinbase.block.vtx[0].GetHash(), 0));
            tx.vout.emplace_back(coinbase.block.vtx[0].vout[0].nValue, control_keys.Script());
            if (expired) tx.nExpiryHeight = height - 1;
            SignTransparent(tx, control_keys.store, control_keys.Script(), coinbase.block.vtx[0].vout[0].nValue,
                wrong_branch ? overwinter - 1 : height, consensus);
            CBlock block = ReadBlock(output, height).block;
            if (height == overwinter) block.vtx[1] = CTransaction(tx);
            else block.vtx.push_back(CTransaction(tx));
            Solve(block, consensus, seed ^ nonce);
            controls.push_back({name, height - 1, ParseBlock(block), target,
                wrong_branch ? boost::optional<uint32_t>(1) : boost::none});
        };
        contextual(overwinter - 1, 3, false, false, "premature-overwinter-format", "transaction_format", 0x2003U);
        contextual(overwinter, 4, true, false, "wrong-overwinter-branch", "branch_id", 0x2004U);
        contextual(overwinter + 1, 5, false, true, "expired-overwinter-transaction", "expiry_height", 0x2005U);
    }

    if (sapling_spend_height != 0) {
        CBlock original = ReadBlock(output, sapling_spend_height).block;
        size_t transaction = SIZE_MAX;
        for (size_t i = 1; i < original.vtx.size(); ++i) if (!original.vtx[i].vShieldedSpend.empty()) { transaction = i; break; }
        if (transaction == SIZE_MAX) throw WireError("retained Sapling spend is absent");
        CBlock bad_proof = original;
        CMutableTransaction proof_tx(bad_proof.vtx[transaction]);
        proof_tx.vShieldedSpend[0].zkproof[0] ^= 1;
        bad_proof.vtx[transaction] = CTransaction(proof_tx);
        Solve(bad_proof, consensus, seed ^ 0x2005U);
        controls.push_back({"malformed-sapling-spend-proof", sapling_spend_height - 1, ParseBlock(bad_proof), "sapling_proof", 6});
        CBlock bad_auth = original;
        CMutableTransaction auth_tx(bad_auth.vtx[transaction]);
        auth_tx.vShieldedSpend[0].spendAuthSig[0] ^= 1;
        bad_auth.vtx[transaction] = CTransaction(auth_tx);
        Solve(bad_auth, consensus, seed ^ 0x2006U);
        controls.push_back({"bad-sapling-spend-auth", sapling_spend_height - 1, ParseBlock(bad_auth), "sapling_spend_auth", 6});
        CBlock bad_binding = original;
        CMutableTransaction binding_tx(bad_binding.vtx[transaction]);
        binding_tx.bindingSig[0] ^= 1;
        bad_binding.vtx[transaction] = CTransaction(binding_tx);
        Solve(bad_binding, consensus, seed ^ 0x2007U);
        controls.push_back({"bad-sapling-binding", sapling_spend_height - 1, ParseBlock(bad_binding), "sapling_binding", 6});
    }

    CBlock subsidy = ReadBlock(output, 1).block;
    CMutableTransaction coinbase(subsidy.vtx[0]);
    if (coinbase.vout.empty()) throw WireError("retained subsidy coinbase has no transparent output");
    coinbase.vout[0].nValue += 1;
    subsidy.vtx[0] = CTransaction(coinbase);
    Solve(subsidy, consensus, seed ^ 0x2008U);
    controls.push_back({"bad-subsidy", 0, ParseBlock(subsidy), "subsidy", boost::none});

    CBlock founders = ReadBlock(output, blossom).block;
    CMutableTransaction founders_coinbase(founders.vtx[0]);
    if (founders_coinbase.vout.size() < 2) throw WireError("retained founders-reward output is absent");
    Keys foreign_founder(seed ^ 0xd1b54a32d192ed03ULL);
    founders_coinbase.vout.back().scriptPubKey = foreign_founder.Script();
    founders.vtx[0] = CTransaction(founders_coinbase);
    Solve(founders, consensus, seed ^ 0x2009U);
    controls.push_back({"bad-founders-reward", blossom - 1, ParseBlock(founders), "founders_reward", boost::none});

    CBlock sapling_commitment = ReadBlock(output, sapling).block;
    sapling_commitment.hashLightClientRoot.begin()[0] ^= 1;
    Solve(sapling_commitment, consensus, seed ^ 0x2009U);
    controls.push_back({"bad-sapling-header-commitment", sapling - 1, ParseBlock(sapling_commitment), "header_commitment", boost::none});

    CBlock heartwood_reset = ReadBlock(output, heartwood).block;
    heartwood_reset.hashLightClientRoot = Keys::Derive(seed, "historical-fixture-v2:invalid-heartwood-history");
    Solve(heartwood_reset, consensus, seed ^ 0x2010U);
    controls.push_back({"bad-heartwood-history-reset", heartwood - 1, ParseBlock(heartwood_reset), "history_reset", boost::none});

    CBlock history = ReadBlock(output, canopy).block;
    history.hashLightClientRoot.begin()[0] ^= 1;
    Solve(history, consensus, seed ^ 0x2010U);
    controls.push_back({"bad-canopy-history-commitment", canopy - 1, ParseBlock(history), "history_reset", boost::none});

    CBlock zip215_pre_canopy = ReadBlock(output, canopy - 1).block;
    zip215_pre_canopy.vtx.push_back(Zip215WeakGroth(control_keys, canopy - 1, consensus));
    Solve(zip215_pre_canopy, consensus, seed ^ 0x2011U);
    controls.push_back({"zip215-weak-key-pre-canopy", canopy - 2, ParseBlock(zip215_pre_canopy), "zip215_legacy_auth", 2});

    CBlock sprout_deposit = ReadBlock(output, canopy).block;
    size_t weak_joinsplit = SIZE_MAX;
    for (size_t i = 1; i < sprout_deposit.vtx.size(); ++i)
        if (!sprout_deposit.vtx[i].vJoinSplit.empty()) { weak_joinsplit = i; break; }
    if (weak_joinsplit == SIZE_MAX) throw WireError("Canopy ZIP215 JoinSplit is absent");
    CMutableTransaction prohibited(sprout_deposit.vtx[weak_joinsplit]);
    prohibited.vJoinSplit[0].vpub_old = 1;
    sprout_deposit.vtx[weak_joinsplit] = CTransaction(prohibited);
    Solve(sprout_deposit, consensus, seed ^ 0x2012U);
    controls.push_back({"canopy-sprout-deposit-prohibited", canopy - 1, ParseBlock(sprout_deposit), "sprout_deposit_prohibition", boost::none});

    CBlock bad_output = ReadBlock(output, heartwood).block;
    if (bad_output.vtx.empty() || bad_output.vtx[0].vShieldedOutput.empty())
        throw WireError("Heartwood shielded coinbase output is absent");
    CMutableTransaction output_tx(bad_output.vtx[0]);
    output_tx.vShieldedOutput[0].zkproof[0] ^= 1;
    bad_output.vtx[0] = CTransaction(output_tx);
    Solve(bad_output, consensus, seed ^ 0x2011U);
    controls.push_back({"malformed-sapling-output-proof", heartwood - 1, ParseBlock(bad_output), "sapling_output_proof", 6});

    CBlock zero_ovk = CoinbaseVariant(ReadBlock(output, heartwood).block, Keys(seed), heartwood, consensus,
        Keys::Derive(seed, "historical-fixture-v2:nonzero-ovk"), libzcash::Zip212Enabled::BeforeZip212);
    Solve(zero_ovk, consensus, seed ^ 0x2012U);
    controls.push_back({"nonzero-ovk-shielded-coinbase", heartwood - 1, ParseBlock(zero_ovk), "zero_ovk", 10});

    CBlock plaintext = CoinbaseVariant(ReadBlock(output, canopy).block, Keys(seed), canopy, consensus,
        uint256(), libzcash::Zip212Enabled::BeforeZip212);
    Solve(plaintext, consensus, seed ^ 0x2013U);
    controls.push_back({"wrong-coinbase-plaintext-version", canopy - 1, ParseBlock(plaintext), "coinbase_plaintext_version", boost::none});

    CBlock funding = ReadBlock(output, canopy).block;
    CMutableTransaction canopy_coinbase(funding.vtx[0]);
    if (!canopy_coinbase.vout.empty()) {
        Keys foreign(seed ^ 0x9e3779b97f4a7c15ULL);
        canopy_coinbase.vout.back().scriptPubKey = foreign.Script();
        funding.vtx[0] = CTransaction(canopy_coinbase);
        funding = CoinbaseVariant(funding, Keys(seed), canopy, consensus, uint256(), libzcash::Zip212Enabled::AfterZip212);
    } else if (!canopy_coinbase.vShieldedOutput.empty()) {
        Keys foreign(seed ^ 0x9e3779b97f4a7c15ULL);
        funding = CoinbaseVariant(funding, foreign, canopy, consensus, uint256(),
            libzcash::Zip212Enabled::AfterZip212, true);
    } else {
        throw WireError("Canopy coinbase has no funding-bearing output");
    }
    Solve(funding, consensus, seed ^ 0x2014U);
    controls.push_back({"bad-canopy-funding", canopy - 1, ParseBlock(funding), "funding_stream", boost::none});

    for (const Control& control : controls) EmitControl(profile, parameters, output, control);
}

} // namespace modern_generator

static void GenerateModern(const historical_eras::Profile& profile, Parameters& parameters,
                           const std::string& output_name, uint32_t target, uint64_t seed,
                           boost::optional<uint32_t> funded_sprout_height) {
    using namespace modern_generator;
    const boost::filesystem::path output(output_name);
    const std::vector<Prefix> prefix = ReadPrefix(output);
    const std::vector<std::string> legacy_control_rows = ReadControlLines(output);
    const uint32_t legacy_last = prefix.back().height;
    const uint32_t sapling = ActivationHeight(profile, "sapling");
    const uint32_t overwinter = ActivationHeight(profile, "overwinter");
    const uint32_t blossom = ActivationHeight(profile, "blossom");
    const uint32_t heartwood = ActivationHeight(profile, "heartwood");
    const uint32_t canopy = ActivationHeight(profile, "canopy");
    uint32_t withdrawal_height = 0;
    uint32_t withdrawal_branch = kNu5BranchId;
    if (legacy_last != std::min(target, sapling - 1)) throw WireError("legacy prefix does not match requested modern generation boundary");
    if (target < canopy + 1) throw WireError("modern generation must include Canopy plus one block");
    if (funded_sprout_height) {
        const uint32_t nu5 = ActivationHeight(profile, "nu5");
        const uint32_t nu6 = ActivationHeight(profile, "nu6");
        if (nu5 == 0 || nu5 == UINT32_MAX || target != nu5 - 1 || nu5 + 1 >= nu6)
            throw WireError("funded Sprout fixture must stop immediately before a nonempty NU5 interval");
        const UniValue& next = profile.Activations()["nu6_1"];
        withdrawal_height = nu5 + 1;
        if (!next.isNull()) {
            const auto nu6_1 = static_cast<uint32_t>(Natural(next, "nu6_1", UINT32_MAX));
            if (nu6 >= nu6_1 - 1) throw WireError("funded Sprout fixture requires NU6 before NU6.1");
            withdrawal_height = nu6 + 1;
            withdrawal_branch = kNu6BranchId;
        }
    }
    Keys keys(seed);
    std::vector<Prefix> all = prefix;
    GrothFixture groth;
    bool have_groth = false;
    OwnedSapling historical_transfer;
    OwnedSapling coinbase_note;
    OwnedSprout funded_sprout;
    uint32_t sapling_spend_height = 0;
    ParsedBlock legacy_coinbase;
    ParsedBlock interstitial_coinbase;
    bool have_legacy_coinbase = false;
    bool have_interstitial_coinbase = false;
    bool have_funded_sprout = false;
    {
        OracleState state(profile, parameters, (output / ".modern-state").string());
        for (uint32_t height = 1; height <= legacy_last; ++height) {
            const ParsedBlock parsed = ReadBlock(output, height);
            RequireAccepted(state.Validate(parsed, true), "modern replay of legacy raw");
            if (parsed.block.vtx.empty() || parsed.block.vtx[0].vout.empty()) continue;
            if (height == 2) {
                legacy_coinbase = parsed;
                have_legacy_coinbase = true;
            } else if (height == 3) {
                interstitial_coinbase = parsed;
                have_interstitial_coinbase = true;
            }
        }
        const Consensus::Params& consensus = parameters.chainparams().GetConsensus();
        const uint32_t maturity = static_cast<uint32_t>(Natural(Field(profile.Subsidy(), "coinbaseMaturity"), "coinbaseMaturity", UINT32_MAX));
        ParsedBlock funding_coinbase;
        if (funded_sprout_height) {
            if (maturity == UINT32_MAX || *funded_sprout_height != maturity + 1 ||
                *funded_sprout_height >= canopy)
                throw WireError("funded Sprout deposit must spend the height-1 coinbase at exact maturity before Canopy");
            funding_coinbase = ReadBlock(output, 1);
            if (funding_coinbase.block.vtx.empty() || !funding_coinbase.block.vtx[0].IsCoinBase() ||
                funding_coinbase.block.vtx[0].vout.empty() ||
                !funding_coinbase.block.vtx[0].vout[0].scriptPubKey.IsPayToPublicKeyHash() ||
                funding_coinbase.block.vtx[0].vout[0].scriptPubKey != keys.Script())
                throw WireError("funded Sprout origin is not the fixture miner's P2PKH coinbase output");
        }
        for (uint32_t height = legacy_last + 1; height <= target; ++height) {
            std::vector<CTransaction> transactions;
            if (height == sapling) {
                groth = ZeroGroth(keys, height, consensus);
                transactions.push_back(groth.transaction);
                have_groth = true;
                if (have_legacy_coinbase && height >= 2 + maturity)
                    transactions.push_back(TransparentToSapling(keys, height, consensus,
                        COutPoint(legacy_coinbase.block.vtx[0].GetHash(), 0), legacy_coinbase.block.vtx[0].vout[0].nValue));
            } else if (height == sapling + 1 && historical_transfer.note && have_interstitial_coinbase &&
                       height >= 3 + maturity) {
                transactions.push_back(TransparentToSapling(keys, height, consensus,
                    COutPoint(interstitial_coinbase.block.vtx[0].GetHash(), 0), interstitial_coinbase.block.vtx[0].vout[0].nValue));
            } else if (height == sapling + 2 && historical_transfer.note) {
                if (historical_transfer.witness.root() == pcoinsTip->GetBestAnchor(SAPLING))
                    throw WireError("historical Sapling anchor did not diverge from source frontier");
                transactions.push_back(SaplingSpend(keys, height, consensus, historical_transfer));
                sapling_spend_height = height;
            } else if (height == canopy && coinbase_note.note) {
                if (coinbase_note.witness.root() == pcoinsTip->GetBestAnchor(SAPLING))
                    throw WireError("shielded coinbase anchor did not survive to Canopy");
                transactions.push_back(SaplingSpend(keys, height, consensus, coinbase_note));
                sapling_spend_height = height;
            }
            if (funded_sprout_height && height == *funded_sprout_height) {
                const SproutMerkleTree prior_tree = ActiveSproutTree();
                const CTransaction deposit = FundedSproutDeposit(keys, height, consensus,
                    COutPoint(funding_coinbase.block.vtx[0].GetHash(), 0),
                    funding_coinbase.block.vtx[0].vout[0].nValue, prior_tree);
                funded_sprout = RecoverFundedSprout(keys, deposit, prior_tree);
                have_funded_sprout = true;
                transactions.push_back(deposit);
            }
            if (height == canopy)
                transactions.push_back(Zip215WeakGroth(keys, height, consensus));
            const bool shielded_coinbase = consensus.NetworkUpgradeActive(static_cast<int>(height), Consensus::UPGRADE_HEARTWOOD);
            CBlock block = NewBlock(parameters, keys, shielded_coinbase, transactions, seed ^ (uint64_t(height) << 19));
            if (height == sapling && transactions.size() > 1)
                historical_transfer = RecoverOwned(keys, consensus, height, block);
            if (height == heartwood) coinbase_note = RecoverOwned(keys, consensus, height, block);
            const ParsedBlock parsed = ParseBlock(block);
            WriteFile(output / RelativeBlock(height), parsed.raw);
            const OracleState::Validation result = state.Validate(parsed, true);
            UniValue attempt(UniValue::VOBJ);
            attempt.pushKV("candidateHeight", Number(height));
            attempt.pushKV("rawSha256", parsed.raw_sha256);
            attempt.pushKV("accepted", UniValue(result.accepted));
            attempt.pushKV("operational", UniValue(result.operational));
            attempt.pushKV("sourceCode", result.code);
            attempt.pushKV("sourceStage", result.stage);
            AppendLine(output / "generation-attempts.jsonl", attempt);
            RequireAccepted(result, "generated modern history");
            if (funded_sprout_height && height == *funded_sprout_height &&
                funded_sprout.witness.root() != pcoinsTip->GetBestAnchor(SPROUT))
                throw WireError("funded Sprout witness does not match the accepted deposit");
            all.push_back({height, parsed.block.GetHash().GetHex(), parsed.raw_sha256});
        }
        if (funded_sprout_height) {
            if (!have_funded_sprout)
                throw WireError("funded Sprout fixture did not create its required deposit");
            WriteSproutWithdrawals(output, keys, withdrawal_height, withdrawal_branch, funded_sprout);
        }
    }
    if (!have_groth || !coinbase_note.note || sapling_spend_height != canopy)
        throw WireError("generator did not construct required Groth and Canopy shielded-coinbase spend events");
    boost::filesystem::remove_all(output / ".modern-state");
    WriteText(output / "prefix.index.jsonl", "");
    for (const Prefix& row : all) WritePrefixRow(output, row);
    WriteText(output / "controls.index.jsonl", "");
    for (const std::string& row : legacy_control_rows) {
        std::ofstream retained((output / "controls.index.jsonl").string(), std::ios::out | std::ios::app | std::ios::binary);
        if (!retained) throw WireError("could not retain legacy control metadata");
        retained << row << '\n';
    }
    GenerateControls(profile, parameters, output, seed, groth, overwinter, sapling, blossom, heartwood, canopy, sapling_spend_height);
    boost::filesystem::remove_all(output / ".modern-control-state");
    WriteManifest(profile, output, target, seed, keys);
}

#endif
