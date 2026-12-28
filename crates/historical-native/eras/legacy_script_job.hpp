// Shared by the legacy adapter and its SDK-backed Script-job driver.
static UniValue Receipt(const UniValue& job, bool ok, const std::string& code, uint64_t sigops = 0, const std::string& merkle = "", bool mutated = false, const std::string& root = "", const std::string& frontier = "", uint64_t proofs = 0, const UniValue* trace = nullptr) {
    UniValue out(UniValue::VOBJ); out.pushKV("job", job); out.pushKV("ok", UniValue(ok)); out.pushKV("code", code);
    out.pushKV("sigops", Number(sigops)); out.pushKV("merkleRoot", merkle); out.pushKV("mutated", UniValue(mutated));
    out.pushKV("sproutRoot", root); out.pushKV("sproutFrontier", frontier); out.pushKV("saplingRoot", ""); out.pushKV("saplingFrontier", "");
    out.pushKV("anchorTrace", trace ? *trace : UniValue(UniValue::VARR)); out.pushKV("history", UniValue()); out.pushKV("recoveredOutputs", UniValue(UniValue::VARR));
    out.pushKV("proofs", Number(proofs)); out.pushKV("spendSignatures", Number(0)); out.pushKV("bindingSignatures", Number(0)); return out;
}

static UniValue LegacyScriptJob(const UniValue& job, const CTransaction& tx, uint64_t height, const Consensus::Params& consensus) {
    const UniValue& previous = Field(job, "previousOutputs");
    if (tx.IsCoinBase()) return Receipt(job, previous.empty(), previous.empty() ? "ok" : "foreign_previous_outputs");
    if (previous.size() != tx.vin.size()) throw WireError("previous output count mismatch");
    PrecomputedTransactionData data(tx);
    const uint32_t branch = CurrentEpochBranchId(static_cast<int>(height), consensus);
    uint64_t sigops = 0;
    for (size_t i = 0; i < tx.vin.size(); ++i) {
        RequireKeys(previous[i], {"scriptPubKey", "value"});
        const int64_t amount = Integer(Field(previous[i], "value"), "previousOutputs.value");
        const std::vector<unsigned char> bytes = HexBytes(Field(previous[i], "scriptPubKey"), "previousOutputs.scriptPubKey", 100000);
        const CScript script(bytes.begin(), bytes.end());
        ScriptError error = SCRIPT_ERR_OK;
        if (!VerifyScript(tx.vin[i].scriptSig, script, SCRIPT_VERIFY_P2SH | SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY,
                          TransactionSignatureChecker(&tx, i, amount, data), branch, &error))
            return Receipt(job, false, "script");
        // The unguarded overload charges non-P2SH locking scripts too.
        if (script.IsPayToScriptHash()) sigops += script.GetSigOpCount(tx.vin[i].scriptSig);
    }
    return Receipt(job, true, "ok", sigops);
}
