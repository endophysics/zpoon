#ifndef ZPOON_HISTORICAL_ERAS_ORACLE_TRACKING_HPP
#define ZPOON_HISTORICAL_ERAS_ORACLE_TRACKING_HPP

#include <map>
#include "coins.h"

namespace historical_eras {

class SourceTracker {
    struct Header { std::string hash; uint64_t time; uint64_t bits; };
    struct Prefix { uint64_t height; std::string hash; std::string sha; };
    struct SproutAnchor { std::vector<unsigned char> frontier; uint64_t leaf_count; };
    std::vector<Header> headers;
    std::vector<Prefix> prefix;
    std::map<std::string, uint256> transactions, sprout_nullifiers, sapling_nullifiers;
    std::map<std::string, SproutAnchor> sprout_anchors;
    std::map<std::string, uint256> sapling_anchors;
    CAmount transparent_pool = 0;

    // Historical snapshot comparison retains the NU7 102-header difficulty window
    // and its 11-header MTP context from genesis, before either rule is active.
    static const size_t kHistoricalHeaderCapacity = 102 + 11;
    template <typename Tree>
    static std::vector<unsigned char> Frontier(const Tree& tree) {
        CDataStream stream(SER_NETWORK, PROTOCOL_VERSION);
        stream << tree;
        return std::vector<unsigned char>(stream.begin(), stream.end());
    }
    static std::string Decimal(arith_uint256 value) {
        std::string digits;
        do {
            const arith_uint256 quotient = value / arith_uint256(10);
            const arith_uint256 remainder = value - quotient * uint32_t(10);
            digits.push_back(static_cast<char>('0' + remainder.GetLow64()));
            value = quotient;
        } while (value != arith_uint256(0));
        std::reverse(digits.begin(), digits.end());
        return digits;
    }
    class Pages {
        std::string component;
        uint64_t ordinal = 0;
        uint64_t count = 0;
        UniValue entries = UniValue(UniValue::VARR);
    public:
        explicit Pages(const std::string& name) : component(name) {}
        void Flush() {
            if (entries.empty()) return;
            UniValue frame = Reply("snapshot_page");
            frame.pushKV("component", component); frame.pushKV("ordinal", Number(ordinal++)); frame.pushKV("entries", entries);
            std::cout << frame.write() << '\n';
            entries = UniValue(UniValue::VARR);
        }
        void Push(const UniValue& entry) { entries.push_back(entry); ++count; if (entries.size() == kSnapshotPageSize) Flush(); }
        uint64_t Finish() { Flush(); return count; }
    };
public:
    // Source CCoins operations resolve both old and same-block inputs. The
    // diagnostic pool includes provably unspendable output value, unlike GetStats.
    static CAmount TransparentDelta(const CBlock& block, int height) {
        CCoinsViewCache view(pcoinsTip);
        CAmount delta = 0;
        for (const CTransaction& tx : block.vtx) {
            if (!tx.IsCoinBase()) for (const CTxIn& input : tx.vin) delta -= view.GetOutputFor(input).nValue;
            for (const CTxOut& output : tx.vout) delta += output.nValue;
            UpdateCoins(tx, view, height);
        }
        return delta;
    }
    void Remember(const CBlock& block, const std::string& raw_sha256, CAmount delta) {
        const uint64_t height = static_cast<uint64_t>(chainActive.Height());
        if (chainActive.Tip() == NULL || chainActive.Tip()->GetBlockHash() != block.GetHash() || prefix.size() != height)
            throw WireError("source did not activate the exact next raw block");
        transparent_pool += delta;
        prefix.push_back({height, block.GetHash().GetHex(), raw_sha256});
        headers.push_back({block.GetHash().GetHex(), block.nTime, block.nBits});
        if (headers.size() > kHistoricalHeaderCapacity) headers.erase(headers.begin());
        if (height != 0) for (const CTransaction& tx : block.vtx) {
            CCoins current;
            if (pcoinsTip->GetCoins(tx.GetHash(), current) && !current.IsPruned()) transactions.emplace(tx.GetHash().GetHex(), tx.GetHash());
            for (const CTxIn& input : tx.vin) if (!tx.IsCoinBase()) {
                CCoins previous;
                if (!pcoinsTip->GetCoins(input.prevout.hash, previous) || previous.IsPruned()) transactions.erase(input.prevout.hash.GetHex());
            }
            for (const JSDescription& js : tx.vJoinSplit) for (const uint256& nf : js.nullifiers) sprout_nullifiers.emplace(nf.GetHex(), nf);
            for (const SpendDescription& spend : tx.vShieldedSpend) sapling_nullifiers.emplace(spend.nullifier.GetHex(), spend.nullifier);
        }
        SproutMerkleTree sprout; SaplingMerkleTree sapling;
        const uint256 sprout_root = pcoinsTip->GetBestAnchor(SPROUT), sapling_root = pcoinsTip->GetBestAnchor(SAPLING);
        if (!pcoinsTip->GetSproutAnchorAt(sprout_root, sprout) || !pcoinsTip->GetSaplingAnchorAt(sapling_root, sapling))
            throw WireError("source does not expose an accepted frontier");
        sprout_anchors.emplace(sprout_root.GetHex(), SproutAnchor{Frontier(sprout), static_cast<uint64_t>(sprout.size())});
        sapling_anchors.emplace(sapling_root.GetHex(), sapling_root);
    }
    void Emit(const Profile& profile, const std::string& era, const UniValue& history, const UniValue& history_peaks) const {
        if (chainActive.Tip() == NULL || prefix.size() != static_cast<size_t>(chainActive.Height()) + 1)
            throw WireError("source observation has incomplete accepted ancestry");
        const CBlockIndex* tip = chainActive.Tip();
        if (!tip->nChainSproutValue || !tip->nChainSaplingValue) throw WireError("source pool balance is unavailable");
        const uint256 sprout_root = pcoinsTip->GetBestAnchor(SPROUT), sapling_root = pcoinsTip->GetBestAnchor(SAPLING);
        SproutMerkleTree sprout; SaplingMerkleTree sapling;
        if (!pcoinsTip->GetSproutAnchorAt(sprout_root, sprout) || !pcoinsTip->GetSaplingAnchorAt(sapling_root, sapling))
            throw WireError("source active snapshot frontier is unavailable");
        UniValue state(UniValue::VOBJ);
        state.pushKV("profileId", profile.id); state.pushKV("profileSha256", profile.sha256);
        state.pushKV("height", Number(tip->nHeight)); state.pushKV("tip", tip->GetBlockHash().GetHex()); state.pushKV("era", era);
        state.pushKV("chainWork", Decimal(tip->nChainWork));
        state.pushKV("sproutRoot", sprout_root.GetHex()); state.pushKV("sproutFrontier", Hex(Frontier(sprout)));
        state.pushKV("sproutLeafCount", Number(static_cast<uint64_t>(sprout.size()))); state.pushKV("sproutValueBalance", Number(static_cast<int64_t>(*tip->nChainSproutValue)));
        state.pushKV("saplingRoot", sapling_root.GetHex()); state.pushKV("saplingFrontier", Hex(Frontier(sapling)));
        state.pushKV("saplingLeafCount", Number(static_cast<uint64_t>(sapling.size()))); state.pushKV("saplingValueBalance", Number(static_cast<int64_t>(*tip->nChainSaplingValue)));
        state.pushKV("transparentValueBalance", Number(static_cast<int64_t>(transparent_pool)));
        state.pushKV("deferredValueBalance", Number(0));
        // This zcashd source lane predates NU7, so its logical reserve is always zero.
        state.pushKV("nsmValueBalance", Number(0));
        state.pushKV("history", history);
        UniValue inactive(UniValue::VARR); inactive.push_back("orchard"); inactive.push_back("ironwood"); state.pushKV("inactiveComponents", inactive);
        UniValue begin = Reply("snapshot_begin"); begin.pushKV("state", state); std::cout << begin.write() << '\n';
        UniValue counts(UniValue::VOBJ);
        { Pages pages("headers"); for (const Header& h : headers) { UniValue entry(UniValue::VOBJ); entry.pushKV("hash", h.hash); entry.pushKV("time", Number(h.time)); entry.pushKV("nBits", Number(h.bits)); pages.Push(entry); } counts.pushKV("headers", Number(pages.Finish())); }
        { Pages pages("utxos"); for (const auto& item : transactions) {
            CCoins coins; if (!pcoinsTip->GetCoins(item.second, coins) || coins.IsPruned()) throw WireError("source live transaction index is stale");
            for (size_t i = 0; i < coins.vout.size(); ++i) if (coins.IsAvailable(i)) {
                UniValue entry(UniValue::VOBJ); entry.pushKV("hash", item.first); entry.pushKV("index", Number(static_cast<uint64_t>(i)));
                entry.pushKV("value", Number(static_cast<int64_t>(coins.vout[i].nValue))); entry.pushKV("scriptPubKey", HexStr(coins.vout[i].scriptPubKey.begin(), coins.vout[i].scriptPubKey.end()));
                entry.pushKV("originHeight", Number(static_cast<uint64_t>(coins.nHeight))); entry.pushKV("coinbase", UniValue(coins.fCoinBase)); entry.pushKV("originVersion", Number(static_cast<int64_t>(coins.nVersion))); pages.Push(entry);
            }
        } counts.pushKV("utxos", Number(pages.Finish())); }
        { Pages pages("sproutAnchors"); for (const auto& item : sprout_anchors) { SproutMerkleTree tree; if (!pcoinsTip->GetSproutAnchorAt(uint256S(item.first), tree) || Frontier(tree) != item.second.frontier || static_cast<uint64_t>(tree.size()) != item.second.leaf_count) throw WireError("source historical Sprout tree changed"); UniValue entry(UniValue::VOBJ); entry.pushKV("root", item.first); entry.pushKV("frontier", Hex(item.second.frontier)); entry.pushKV("leafCount", Number(item.second.leaf_count)); pages.Push(entry); } counts.pushKV("sproutAnchors", Number(pages.Finish())); }
        { Pages pages("sproutNullifiers"); for (const auto& item : sprout_nullifiers) { if (!pcoinsTip->GetNullifier(item.second, SPROUT)) throw WireError("source Sprout nullifier is absent"); pages.Push(UniValue(item.first)); } counts.pushKV("sproutNullifiers", Number(pages.Finish())); }
        { Pages pages("saplingAnchors"); for (const auto& item : sapling_anchors) { SaplingMerkleTree tree; if (!pcoinsTip->GetSaplingAnchorAt(item.second, tree)) throw WireError("source Sapling anchor is absent"); pages.Push(UniValue(item.first)); } counts.pushKV("saplingAnchors", Number(pages.Finish())); }
        { Pages pages("saplingNullifiers"); for (const auto& item : sapling_nullifiers) { if (!pcoinsTip->GetNullifier(item.second, SAPLING)) throw WireError("source Sapling nullifier is absent"); pages.Push(UniValue(item.first)); } counts.pushKV("saplingNullifiers", Number(pages.Finish())); }
        { Pages pages("historyPeaks"); for (size_t i = 0; i < history_peaks.size(); ++i) pages.Push(history_peaks[i]); counts.pushKV("historyPeaks", Number(pages.Finish())); }
        { Pages pages("prefix"); for (const Prefix& item : prefix) { UniValue entry(UniValue::VOBJ); entry.pushKV("height", Number(item.height)); entry.pushKV("blockHash", item.hash); entry.pushKV("rawSha256", item.sha); pages.Push(entry); } counts.pushKV("prefix", Number(pages.Finish())); }
        UniValue end = Reply("snapshot_end"); end.pushKV("counts", counts); std::cout << end.write() << '\n' << std::flush;
    }
};
} // namespace historical_eras
#endif
