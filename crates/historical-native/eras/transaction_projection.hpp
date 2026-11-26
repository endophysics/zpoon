#ifndef ZPOON_HISTORICAL_ERAS_TRANSACTION_PROJECTION_HPP
#define ZPOON_HISTORICAL_ERAS_TRANSACTION_PROJECTION_HPP

#include "primitives/transaction.h"
#include "streams.h"

namespace historical_eras {
inline UniValue ProjectTx(const CTransaction& tx) {
    UniValue out(UniValue::VOBJ);
    out.pushKV("hash", tx.GetHash().GetHex());
    out.pushKV("version", Number(static_cast<int64_t>(tx.nVersion)));
    out.pushKV("overwintered", UniValue(tx.fOverwintered));
    out.pushKV("versionGroupId", Number(static_cast<uint64_t>(tx.nVersionGroupId)));
    out.pushKV("expiryHeight", Number(static_cast<uint64_t>(tx.nExpiryHeight)));
    out.pushKV("saplingBalance", Number(static_cast<int64_t>(tx.valueBalance)));
    CDataStream raw(SER_NETWORK, PROTOCOL_VERSION);
    raw << tx;
    out.pushKV("rawSize", Number(static_cast<uint64_t>(raw.size())));
    out.pushKV("lockTime", Number(static_cast<uint64_t>(tx.nLockTime)));
    UniValue inputs(UniValue::VARR), outputs(UniValue::VARR), joinsplits(UniValue::VARR);
    UniValue spends(UniValue::VARR), commitments(UniValue::VARR);
    for (const CTxIn& input : tx.vin) {
        UniValue item(UniValue::VOBJ);
        item.pushKV("prevHash", input.prevout.hash.GetHex());
        item.pushKV("index", Number(static_cast<uint64_t>(input.prevout.n)));
        item.pushKV("sequence", Number(static_cast<uint64_t>(input.nSequence)));
        item.pushKV("scriptSig", HexStr(input.scriptSig.begin(), input.scriptSig.end()));
        inputs.push_back(item);
    }
    for (const CTxOut& output : tx.vout) {
        UniValue item(UniValue::VOBJ);
        item.pushKV("value", Number(static_cast<int64_t>(output.nValue)));
        item.pushKV("scriptPubKey", HexStr(output.scriptPubKey.begin(), output.scriptPubKey.end()));
        outputs.push_back(item);
    }
    for (const JSDescription& js : tx.vJoinSplit) {
        UniValue item(UniValue::VOBJ), nullifiers(UniValue::VARR), cm(UniValue::VARR);
        item.pushKV("vpubOld", Number(static_cast<int64_t>(js.vpub_old)));
        item.pushKV("vpubNew", Number(static_cast<int64_t>(js.vpub_new)));
        item.pushKV("anchor", js.anchor.GetHex());
        for (const uint256& nf : js.nullifiers) nullifiers.push_back(nf.GetHex());
        for (const uint256& commitment : js.commitments) cm.push_back(commitment.GetHex());
        item.pushKV("nullifiers", nullifiers);
        item.pushKV("commitments", cm);
        joinsplits.push_back(item);
    }
    for (const SpendDescription& spend : tx.vShieldedSpend) {
        UniValue item(UniValue::VOBJ);
        item.pushKV("anchor", spend.anchor.GetHex());
        item.pushKV("nullifier", spend.nullifier.GetHex());
        spends.push_back(item);
    }
#ifdef ZPOON_LEGACY_SAPLING_CM
    for (const OutputDescription& output : tx.vShieldedOutput) commitments.push_back(output.cm.GetHex());
#else
    for (const OutputDescription& output : tx.vShieldedOutput) commitments.push_back(output.cmu.GetHex());
#endif
    out.pushKV("inputs", inputs);
    out.pushKV("outputs", outputs);
    out.pushKV("joinSplits", joinsplits);
    out.pushKV("saplingSpends", spends);
    out.pushKV("saplingCommitments", commitments);
    return out;
}
} // namespace historical_eras
#endif
