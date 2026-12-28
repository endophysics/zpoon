// Included inside legacy_era_adapter.cpp's anonymous namespace, only in the
// verifier-only build. Profile fields here are exactly those read by the
// selected primitives, not a second chain-parameter or consensus validator.
class Parameters {
public:
    Parameters(const Profile& profile, const std::string& directory) {
        if (profile.Mainnet()) throw WireError("verifier-only legacy primitives require a configured profile");
        if (std::string(sodium_version_string()) != "1.0.15")
            throw WireError("verifier-only legacy primitives require pinned libsodium 1.0.15");
        if (sodium_init() < 0) throw WireError("libsodium initialization failed");
        for (auto& upgrade : settings.vUpgrades)
            upgrade.nActivationHeight = Consensus::NetworkUpgrade::NO_ACTIVATION_HEIGHT;
        settings.vUpgrades[Consensus::BASE_SPROUT].nActivationHeight = Consensus::NetworkUpgrade::ALWAYS_ACTIVE;
        for (const auto& entry : {std::make_pair(Consensus::UPGRADE_OVERWINTER, "overwinter"),
                                  std::make_pair(Consensus::UPGRADE_SAPLING, "sapling"),
                                  std::make_pair(Consensus::UPGRADE_BLOSSOM, "blossom")})
            settings.vUpgrades[entry.first].nActivationHeight = Activation(profile.Activations(), entry.second);
        const UniValue& pow = profile.Pow();
        settings.nEquihashN = Natural(Field(pow, "equihashN"), "pow.equihashN", UINT32_MAX);
        settings.nEquihashK = Natural(Field(pow, "equihashK"), "pow.equihashK", UINT32_MAX);
        settings.powLimit = Hash32(Field(pow, "powLimit"), "pow.powLimit");
        const UniValue& origin = profile.Genesis();
        auto source = ParseBlock(Field(origin, "rawHex"));
        SproutMerkleTree tree;
        if (source.block.GetHash() != Hash32(Field(origin, "blockHash"), "genesis.blockHash") ||
            source.raw_sha256 != String(Field(origin, "rawSha256"), "genesis.rawSha256") ||
            tree.root() != Hash32(Field(origin, "emptySproutRoot"), "genesis.emptySproutRoot") ||
            Hex(Encode(tree)) != String(Field(origin, "emptySproutFrontier"), "genesis.emptySproutFrontier"))
            throw WireError("profile genesis does not bind legacy parser and Sprout tree");
        initial = std::move(source.block);
        LoadLegacyPhgr(profile.ParameterPath(directory, "sprout-verifying.key").string());
    }
    const Consensus::Params& consensus() const { return settings; }
    const CBlock& genesis() const { return initial; }
    bool verify(const JSDescription& js, libzcash::ProofVerifier& verifier, const uint256& public_key) const {
        return VerifyLegacyPhgr(js, verifier, public_key);
    }
private:
    Consensus::Params settings{};
    CBlock initial;
    ECCVerifyHandle verify_handle;
};
