#ifndef ZPOON_HISTORICAL_ERAS_SOURCE_PROJECTION_HPP
#define ZPOON_HISTORICAL_ERAS_SOURCE_PROJECTION_HPP

static UniValue SourceConsensusProjection(const CChainParams& params) {
    const Consensus::Params& consensus = params.GetConsensus();
    const ParsedBlock original = ParseBlock(params.GenesisBlock());
    SproutMerkleTree sprout; SaplingMerkleTree sapling;
    UniValue genesis(UniValue::VOBJ);
    genesis.pushKV("blockHash", original.block.GetHash().GetHex()); genesis.pushKV("rawSha256", original.raw_sha256); genesis.pushKV("rawHex", Hex(original.raw));
    genesis.pushKV("emptySproutRoot", sprout.root().GetHex()); genesis.pushKV("emptySproutFrontier", Hex(Encode(sprout)));
    genesis.pushKV("emptySaplingRoot", sapling.root().GetHex()); genesis.pushKV("emptySaplingFrontier", Hex(Encode(sapling)));
    UniValue activations(UniValue::VOBJ);
    for (const auto& item : std::vector<std::pair<const char*, Consensus::UpgradeIndex> >{{"overwinter", Consensus::UPGRADE_OVERWINTER}, {"sapling", Consensus::UPGRADE_SAPLING}, {"blossom", Consensus::UPGRADE_BLOSSOM}, {"heartwood", Consensus::UPGRADE_HEARTWOOD}, {"canopy", Consensus::UPGRADE_CANOPY}}) {
        const int height = consensus.vUpgrades[item.second].nActivationHeight;
        activations.pushKV(item.first, height == Consensus::NetworkUpgrade::NO_ACTIVATION_HEIGHT ? UniValue() : Number(height));
    }
    UniValue pow(UniValue::VOBJ);
    pow.pushKV("equihashN", Number(consensus.nEquihashN)); pow.pushKV("equihashK", Number(consensus.nEquihashK)); pow.pushKV("powLimit", consensus.powLimit.GetHex());
    pow.pushKV("averagingWindow", Number(consensus.nPowAveragingWindow)); pow.pushKV("maxAdjustUp", Number(consensus.nPowMaxAdjustUp)); pow.pushKV("maxAdjustDown", Number(consensus.nPowMaxAdjustDown));
    pow.pushKV("preBlossomSpacing", Number(consensus.nPreBlossomPowTargetSpacing)); pow.pushKV("postBlossomSpacing", Number(consensus.nPostBlossomPowTargetSpacing));
    pow.pushKV("noRetargeting", UniValue(false));
    pow.pushKV("minDifficultyAfterParentHeight", consensus.nPowAllowMinDifficultyBlocksAfterHeight ? Number(*consensus.nPowAllowMinDifficultyBlocksAfterHeight) : UniValue());
    UniValue subsidy(UniValue::VOBJ);
    subsidy.pushKV("maxMoney", Number(static_cast<int64_t>(MAX_MONEY))); subsidy.pushKV("maxSubsidy", Number(static_cast<int64_t>(25 * COIN / 2)));
    subsidy.pushKV("slowStartInterval", Number(consensus.nSubsidySlowStartInterval));
    subsidy.pushKV("preBlossomHalvingInterval", Number(consensus.nPreBlossomSubsidyHalvingInterval)); subsidy.pushKV("postBlossomHalvingInterval", Number(consensus.nPostBlossomSubsidyHalvingInterval));
    subsidy.pushKV("coinbaseMaturity", Number(COINBASE_MATURITY)); subsidy.pushKV("coinbaseMustBeShielded", UniValue(consensus.fCoinbaseMustBeShielded));
    KeyIO key_io(params); UniValue founders(UniValue::VARR);
    for (const std::string& address : params.*ChainParamsAccess::FoundersSlot()) {
        const CTxDestination destination = key_io.DecodeDestination(address);
        if (!IsValidDestination(destination)) throw WireError("source founders address is invalid");
        const CScript script = GetScriptForDestination(destination);
        UniValue founder(UniValue::VOBJ); founder.pushKV("address", address); founder.pushKV("scriptPubKey", HexStr(script.begin(), script.end())); founders.push_back(founder);
    }
    subsidy.pushKV("founders", founders); subsidy.pushKV("fundingPeriodLength", Number(consensus.nFundingPeriodLength));
    UniValue streams(UniValue::VARR);
    for (uint32_t id = 0; id < Consensus::MAX_FUNDING_STREAMS; ++id) {
        if (!consensus.vFundingStreams[id]) continue;
        const Consensus::FundingStream& source = *consensus.vFundingStreams[id];
        UniValue stream(UniValue::VOBJ); stream.pushKV("id", Number(id)); stream.pushKV("startHeight", Number(source.GetStartHeight())); stream.pushKV("endHeight", Number(source.GetEndHeight()));
        stream.pushKV("numerator", Number(Consensus::FundingStreamInfo[id].valueNumerator)); stream.pushKV("denominator", Number(Consensus::FundingStreamInfo[id].valueDenominator));
        UniValue recipients(UniValue::VARR);
        for (const Consensus::FundingStreamAddress& address : source.GetAddresses()) {
            UniValue recipient(UniValue::VOBJ);
            if (const CScript* script = boost::get<CScript>(&address)) {
                CTxDestination destination;
                if (!ExtractDestination(*script, destination)) throw WireError("source funding script is not address-encodable");
                recipient.pushKV("kind", "transparent"); recipient.pushKV("encoded", key_io.EncodeDestination(destination)); recipient.pushKV("scriptPubKey", HexStr(script->begin(), script->end()));
            } else if (const libzcash::SaplingPaymentAddress* sapling_address = boost::get<libzcash::SaplingPaymentAddress>(&address)) {
                CDataStream encoded(SER_NETWORK, PROTOCOL_VERSION); encoded << *sapling_address;
                recipient.pushKV("kind", "sapling"); recipient.pushKV("encoded", key_io.EncodePaymentAddress(libzcash::PaymentAddress(*sapling_address)));
                recipient.pushKV("scriptPubKey", HexStr(encoded.begin(), encoded.end()));
            } else throw WireError("source funding recipient has an unknown variant");
            recipients.push_back(recipient);
        }
        stream.pushKV("recipients", recipients); streams.push_back(stream);
    }
    subsidy.pushKV("fundingStreams", streams);
    UniValue exceptions(UniValue::VOBJ);
    exceptions.pushKV("localFutureSeconds", Number(7200)); exceptions.pushKV("mtpFutureSeconds", Number(5400));
    exceptions.pushKV("mtpFutureFirstHeight", consensus.nFutureTimestampSoftForkHeight == INT32_MAX ? UniValue() : Number(consensus.nFutureTimestampSoftForkHeight));
    exceptions.pushKV("zip209Enabled", UniValue(params.ZIP209Enabled()));
    UniValue checkpoint;
    if (params.SproutValuePoolCheckpointHeight() != 0) {
        checkpoint.setObject(); checkpoint.pushKV("height", Number(static_cast<int64_t>(params.SproutValuePoolCheckpointHeight())));
        checkpoint.pushKV("blockHash", params.SproutValuePoolCheckpointBlockHash().GetHex()); checkpoint.pushKV("value", Number(static_cast<int64_t>(params.SproutValuePoolCheckpointBalance())));
    }
    exceptions.pushKV("sproutBalanceCheckpoint", checkpoint);
    UniValue result(UniValue::VOBJ); result.pushKV("genesis", genesis); result.pushKV("activations", activations); result.pushKV("pow", pow); result.pushKV("subsidy", subsidy); result.pushKV("exceptions", exceptions);
    return result;
}

// This SDK verifies only candidates before the profile's NU5 boundary. Later
// schedule groups are deliberately outside its interval, not source facts.
static bool InSourceVerificationInterval(const Profile& profile, const UniValue& stream) {
    const UniValue& nu5 = Field(profile.Activations(), "nu5");
    return nu5.isNull() || Natural(Field(stream, "startHeight"), "funding.startHeight", UINT32_MAX) <
        Natural(nu5, "nu5", UINT32_MAX);
}

static UniValue ProfileSourceProjection(const Profile& profile) {
    const UniValue& consensus = profile.Consensus();
    UniValue activations(UniValue::VOBJ);
    for (const char* name : {"overwinter", "sapling", "blossom", "heartwood", "canopy"})
        activations.pushKV(name, Field(profile.Activations(), name));
    const UniValue& subsidy_source = Field(consensus, "subsidy");
    UniValue subsidy(UniValue::VOBJ);
    for (const char* name : {"maxMoney", "maxSubsidy", "slowStartInterval", "preBlossomHalvingInterval",
        "postBlossomHalvingInterval", "coinbaseMaturity", "coinbaseMustBeShielded", "founders", "fundingPeriodLength"})
        subsidy.pushKV(name, Field(subsidy_source, name));
    UniValue streams(UniValue::VARR);
    const UniValue& configured = Field(subsidy_source, "fundingStreams");
    for (size_t i = 0; i < configured.size(); ++i)
        if (InSourceVerificationInterval(profile, configured[i])) streams.push_back(configured[i]);
    subsidy.pushKV("fundingStreams", streams);
    UniValue result(UniValue::VOBJ);
    result.pushKV("genesis", Field(consensus, "genesis"));
    result.pushKV("activations", activations);
    result.pushKV("pow", Field(consensus, "pow"));
    result.pushKV("subsidy", subsidy);
    result.pushKV("exceptions", Field(consensus, "exceptions"));
    return result;
}

static bool SameProjection(const UniValue& left, const UniValue& right) {
    if (left.getType() != right.getType()) return false;
    if (left.isObject()) {
        if (left.size() != right.size()) return false;
        for (const std::string& key : left.getKeys()) if (!right.exists(key) || !SameProjection(left[key], right[key])) return false;
        return true;
    }
    if (left.isArray()) {
        if (left.size() != right.size()) return false;
        for (size_t i = 0; i < left.size(); ++i) if (!SameProjection(left[i], right[i])) return false;
        return true;
    }
    return left.write() == right.write();
}

static UniValue DescribeSource(const std::string& network) {
    if (network != "mainnet" && network != "regtest" && network != "testnet") throw WireError("unknown original source network");
    SelectParams(network == "mainnet" ? CBaseChainParams::MAIN : network == "regtest" ? CBaseChainParams::REGTEST : CBaseChainParams::TESTNET);
    const CChainParams& params = Params();
    UniValue result = Reply("ok"); result.pushKV("sourcePin", kSourcePin);
    UniValue selected(UniValue::VOBJ); selected.pushKV("kind", network == "mainnet" ? "mainnet" : "configured_regtest");
    selected.pushKV("addressNetwork", network == "mainnet" ? "mainnet" : "testnet"); selected.pushKV("name", network == "mainnet" ? "Mainnet" : network);
    selected.pushKV("magic", HexStr(params.MessageStart(), params.MessageStart() + 4)); selected.pushKV("zebraCompatible", UniValue(network == "mainnet"));
    result.pushKV("network", selected); result.pushKV("consensus", SourceConsensusProjection(params));
    result.pushKV("nu5ScheduleSource", "absent from4.1.1; an explicit public stopping schedule is bound independently to pinned Zebra");
    result.pushKV("configuration", "original selected source network, without overrides");
    return result;
}
#endif
