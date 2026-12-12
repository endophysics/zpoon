#ifndef ZPOON_HISTORICAL_ERAS_ADAPTER_COMMON_HPP
#define ZPOON_HISTORICAL_ERAS_ADAPTER_COMMON_HPP

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <boost/filesystem.hpp>
#include <boost/optional.hpp>

#include "crypto/sha256.h"
#include "univalue.h"
#include "utilstrencodings.h"

namespace historical_eras {

static const size_t kMaxLine = 64 * 1024 * 1024;
static const size_t kMaxRawBlock = 2 * 1000 * 1000;
static const size_t kSnapshotPageSize = 256;

class WireError : public std::runtime_error {
public:
    explicit WireError(const std::string& text) : std::runtime_error(text) {}
};

inline UniValue Number(uint64_t value) {
    UniValue out;
    if (!out.setNumStr(std::to_string(value))) throw WireError("invalid unsigned number");
    return out;
}
inline UniValue Number(int64_t value) {
    UniValue out;
    if (!out.setNumStr(std::to_string(value))) throw WireError("invalid signed number");
    return out;
}
inline UniValue Number(int value) { return Number(static_cast<int64_t>(value)); }
inline UniValue Number(unsigned int value) { return Number(static_cast<uint64_t>(value)); }

inline void RequireKeys(const UniValue& object, const std::set<std::string>& expected) {
    if (!object.isObject()) throw WireError("object required");
    const std::vector<std::string> keys = object.getKeys();
    const std::set<std::string> actual(keys.begin(), keys.end());
    if (actual != expected || actual.size() != object.size())
        throw WireError("unexpected or duplicate object key set");
}
inline const UniValue& Field(const UniValue& object, const std::string& name) {
    if (!object.exists(name)) throw WireError("missing field " + name);
    return object[name];
}
inline std::string String(const UniValue& value, const char* label) {
    if (!value.isStr()) throw WireError(std::string(label) + " must be a string");
    return value.get_str();
}
inline bool Bool(const UniValue& value, const char* label) {
    if (!value.isBool()) throw WireError(std::string(label) + " must be a bool");
    return value.get_bool();
}
inline uint64_t Natural(const UniValue& value, const char* label, uint64_t maximum) {
    if (!value.isNum()) throw WireError(std::string(label) + " must be a JSON number");
    const std::string raw = value.getValStr();
    if (raw.empty() || raw[0] == '-' || (raw.size() > 1 && raw[0] == '0'))
        throw WireError(std::string(label) + " is not a canonical natural");
    uint64_t out = 0;
    for (char ch : raw) {
        if (ch < '0' || ch > '9') throw WireError(std::string(label) + " is out of range");
        const uint64_t digit = static_cast<uint64_t>(ch - '0');
        if (digit > maximum || out > (maximum - digit) / 10) throw WireError(std::string(label) + " is out of range");
        out = out * 10 + digit;
    }
    return out;
}
inline int64_t Integer(const UniValue& value, const char* label) {
    if (!value.isNum()) throw WireError(std::string(label) + " must be a JSON number");
    const std::string raw = value.getValStr();
    const bool negative = !raw.empty() && raw[0] == '-';
    const size_t first = negative ? 1 : 0;
    if (raw.empty() || raw == "-0" || first == raw.size() || (raw.size() - first > 1 && raw[first] == '0'))
        throw WireError(std::string(label) + " is not a canonical integer");
    uint64_t out = 0;
    const uint64_t limit = negative ? static_cast<uint64_t>(INT64_MAX) + 1 : static_cast<uint64_t>(INT64_MAX);
    for (size_t i = first; i < raw.size(); ++i) {
        if (raw[i] < '0' || raw[i] > '9' || out > (limit - static_cast<uint64_t>(raw[i] - '0')) / 10)
            throw WireError(std::string(label) + " is out of range");
        out = out * 10 + static_cast<uint64_t>(raw[i] - '0');
    }
    if (!negative) return static_cast<int64_t>(out);
    return out == static_cast<uint64_t>(INT64_MAX) + 1 ? INT64_MIN : -static_cast<int64_t>(out);
}
inline bool LowerHex(const std::string& text, size_t bytes, bool empty = false) {
    if (text.empty()) return empty;
    if (text.size() != bytes * 2) return false;
    for (char ch : text)
        if (!((ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f'))) return false;
    return true;
}
inline std::vector<unsigned char> HexBytes(const UniValue& value, const char* label, size_t maximum, bool empty = true) {
    const std::string text = String(value, label);
    if (text.size() % 2 || text.size() / 2 > maximum || (!empty && text.empty()))
        throw WireError(std::string(label) + " has invalid length");
    for (char ch : text)
        if (!((ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f')))
            throw WireError(std::string(label) + " must be lowercase hex");
    return ParseHex(text);
}
inline std::string Hex(const std::vector<unsigned char>& bytes) { return HexStr(bytes.begin(), bytes.end()); }
template <size_t N>
inline std::string Hex(const std::array<unsigned char, N>& bytes) { return HexStr(bytes.begin(), bytes.end()); }

inline std::vector<unsigned char> ReadBytes(const boost::filesystem::path& path) {
    std::ifstream input(path.string(), std::ios::binary);
    if (!input) throw WireError("could not open " + path.string());
    input.seekg(0, std::ios::end);
    const std::streamoff size = input.tellg();
    if (size < 0 || static_cast<uint64_t>(size) > 4 * 1024 * 1024)
        throw WireError("file size outside adapter bound: " + path.string());
    input.seekg(0, std::ios::beg);
    std::vector<unsigned char> result(static_cast<size_t>(size));
    if (!result.empty()) input.read(reinterpret_cast<char*>(result.data()), result.size());
    if (!input && !input.eof()) throw WireError("could not read " + path.string());
    return result;
}
inline std::string Sha256(const std::vector<unsigned char>& bytes) {
    CSHA256 hasher;
    if (!bytes.empty()) hasher.Write(bytes.data(), bytes.size());
    std::array<unsigned char, CSHA256::OUTPUT_SIZE> digest;
    hasher.Finalize(digest.data());
    return Hex(digest);
}
inline std::string FileSha256(const boost::filesystem::path& path) {
    std::ifstream input(path.string(), std::ios::binary);
    if (!input) throw WireError("could not open parameter file " + path.string());
    CSHA256 hasher;
    std::array<unsigned char, 32768> chunk;
    while (input) {
        input.read(reinterpret_cast<char*>(chunk.data()), chunk.size());
        const std::streamsize read = input.gcount();
        if (read > 0) hasher.Write(chunk.data(), static_cast<size_t>(read));
    }
    if (!input.eof()) throw WireError("could not read parameter file " + path.string());
    std::array<unsigned char, CSHA256::OUTPUT_SIZE> digest;
    hasher.Finalize(digest.data());
    return Hex(digest);
}

struct ParameterFile {
    std::string name;
    std::string sha256;
    uint64_t bytes;
    std::string role;
};

struct Profile {
    std::vector<unsigned char> raw;
    std::string sha256;
    UniValue document;
    std::string id;
    std::string network_kind;
    std::string address_network;
    std::vector<ParameterFile> parameters;

    bool Mainnet() const { return network_kind == "mainnet"; }
    const UniValue& Consensus() const { return document["consensus"]; }
    const UniValue& Genesis() const { return Consensus()["genesis"]; }
    const UniValue& Activations() const { return Consensus()["activations"]; }
    const UniValue& Pow() const { return Consensus()["pow"]; }
    const UniValue& Subsidy() const { return Consensus()["subsidy"]; }
    const UniValue& Exceptions() const { return Consensus()["exceptions"]; }

    static void CheckStringHex(const UniValue& object, const char* name, size_t bytes, bool allow_empty = false) {
        if (!LowerHex(String(Field(object, name), name), bytes, allow_empty))
            throw WireError(std::string("profile ") + name + " has invalid lowercase hex");
    }
    static void CheckNullableHeight(const UniValue& object, const char* name) {
        const UniValue& value = Field(object, name);
        if (!value.isNull()) Natural(value, name, UINT32_MAX);
    }
    static int64_t FloorDivide(int64_t value, int64_t divisor) {
        if (value >= 0) return value / divisor;
        return -(((-value) + divisor - 1) / divisor);
    }
    static void CheckRecipient(const UniValue& item) {
        const std::string kind = String(Field(item, "kind"), "recipient.kind");
        if (kind == "deferred") {
            RequireKeys(item, {"kind"});
            return;
        }
        RequireKeys(item, {"encoded", "kind", "scriptPubKey"});
        if (kind != "transparent" && kind != "sapling") throw WireError("unknown funding recipient kind");
        const std::string script = String(Field(item, "scriptPubKey"), "recipient.scriptPubKey");
        if (kind == "sapling") {
            if (!LowerHex(script, 43)) throw WireError("Sapling funding script must be a 43-byte address");
        } else if (script.empty() || script.size() % 2 || script.size() > 20000 ||
            !HexBytes(Field(item, "scriptPubKey"), "recipient.scriptPubKey", 10000, false).size()) {
            throw WireError("transparent funding script invalid");
        }
        if (String(Field(item, "encoded"), "recipient.encoded").empty()) throw WireError("funding recipient address missing");
    }
    static void CheckLockboxDisbursements(const UniValue& subsidy, bool has_nu6_1) {
        if (!subsidy.exists("lockboxDisbursements")) return;
        const UniValue& configured = Field(subsidy, "lockboxDisbursements");
        if (!configured.isArray()) throw WireError("lockbox disbursements are not an array");
        if (!configured.empty() && !has_nu6_1) throw WireError("lockbox disbursements require NU6.1");
        int64_t total = 0;
        for (size_t i = 0; i < configured.size(); ++i) {
            const UniValue& disbursement = configured[i];
            RequireKeys(disbursement, {"address", "scriptPubKey", "value"});
            if (String(Field(disbursement, "address"), "lockbox.address").empty())
                throw WireError("lockbox disbursement address is empty");
            (void)HexBytes(Field(disbursement, "scriptPubKey"), "lockbox.scriptPubKey", 10000, false);
            const int64_t value = Integer(Field(disbursement, "value"), "lockbox.value");
            if (value < 0 || value > 2100000000000000LL - total)
                throw WireError("lockbox disbursement total is outside the monetary domain");
            total += value;
        }
    }

    struct FundingGroup {
        uint32_t start, end;
        std::array<bool, 4> ids;
        std::vector<const UniValue*> streams;
        FundingGroup(uint32_t start, uint32_t end) : start(start), end(end), ids{{false, false, false, false}} {}
    };
    static void CheckFundingStreams(const UniValue& subsidy, const UniValue& activations, uint32_t funding_period,
        uint32_t slow_start, uint32_t pre_halving, uint32_t post_halving, uint32_t nu7_height) {
        const UniValue& configured = Field(subsidy, "fundingStreams");
        if (!configured.isArray() || configured.size() > 32) throw WireError("funding streams outside source bounds");
        const UniValue& canopy = Field(activations, "canopy");
        if (canopy.isNull()) throw WireError("funding streams require Canopy");
        const uint32_t canopy_height = static_cast<uint32_t>(Natural(canopy, "canopy", UINT32_MAX));
        const bool has_nu6 = activations.exists("nu6") && !Field(activations, "nu6").isNull();
        const bool has_nu6_1 = activations.exists("nu6_1") && !Field(activations, "nu6_1").isNull();
        const uint32_t nu6_height = has_nu6
            ? static_cast<uint32_t>(Natural(Field(activations, "nu6"), "nu6", UINT32_MAX))
            : 0;
        const uint32_t nu6_1_height = has_nu6_1
            ? static_cast<uint32_t>(Natural(Field(activations, "nu6_1"), "nu6_1", UINT32_MAX))
            : 0;
        if (!configured.empty() && funding_period == 0) throw WireError("funding streams require a nonzero period");
        const uint64_t unscaled_first_halving = uint64_t(pre_halving) + slow_start / 2;
        const uint64_t blossom_height = Natural(Field(activations, "blossom"), "blossom", UINT32_MAX);
        const uint64_t blossom_first_halving = unscaled_first_halving > blossom_height
            ? (unscaled_first_halving - blossom_height) * 2 + blossom_height
            : unscaled_first_halving;
        // Validate the whole carried recipient table, even though this zcashd
        // sidecar itself only executes the pre-NU5 part of the profile.
        constexpr int64_t nu7_spacing_ratio = 3;
        const int64_t first_halving = nu7_height != 0 && nu7_height < blossom_first_halving
            ? nu7_height + nu7_spacing_ratio * (blossom_first_halving - nu7_height)
            : blossom_first_halving;
        const int64_t phase = int64_t(post_halving) - first_halving;
        const auto address_period = [&](uint32_t height) {
            if (nu7_height == 0 || height < nu7_height)
                return FloorDivide(int64_t(height) + phase, funding_period);
            const int64_t elapsed = nu7_spacing_ratio * (int64_t(nu7_height) + phase) + (height - nu7_height);
            return FloorDivide(elapsed, nu7_spacing_ratio * funding_period);
        };
        std::vector<FundingGroup> groups;
        for (size_t i = 0; i < configured.size(); ++i) {
            const UniValue& stream = configured[i];
            RequireKeys(stream, {"denominator", "endHeight", "id", "numerator", "recipients", "startHeight"});
            const uint32_t id = static_cast<uint32_t>(Natural(Field(stream, "id"), "funding.id", UINT32_MAX));
            const uint32_t start = static_cast<uint32_t>(Natural(Field(stream, "startHeight"), "funding.startHeight", UINT32_MAX));
            const uint32_t end = static_cast<uint32_t>(Natural(Field(stream, "endHeight"), "funding.endHeight", UINT32_MAX));
            if (id > 3 || start >= end || start < canopy_height ||
                Natural(Field(stream, "denominator"), "funding.denominator", UINT32_MAX) != 100)
                throw WireError("invalid funding stream range, ID, or denominator");
            FundingGroup* group = NULL;
            for (size_t j = 0; j < groups.size(); ++j) if (groups[j].start == start && groups[j].end == end) { group = &groups[j]; break; }
            if (group == NULL) { groups.push_back(FundingGroup(start, end)); group = &groups.back(); }
            if (group->ids[id]) throw WireError("duplicate funding stream ID in group");
            group->ids[id] = true; group->streams.push_back(&stream);
        }
        for (size_t i = 0; i < groups.size(); ++i) for (size_t j = i + 1; j < groups.size(); ++j)
            if (groups[i].start < groups[j].end && groups[j].start < groups[i].end)
                throw WireError("funding stream groups overlap");
        for (const FundingGroup& group : groups) {
            const bool old_group = !has_nu6 || group.start < nu6_height;
            if (!old_group && group.start != nu6_height && (!has_nu6_1 || group.start != nu6_1_height))
                throw WireError("post-Canopy funding group must begin at NU6 or NU6.1");
            const size_t required = old_group ? 3 : 2;
            if (group.streams.size() != required) throw WireError("incomplete funding stream group");
            for (const UniValue* stream : group.streams) {
                const uint32_t id = static_cast<uint32_t>(Natural(Field(*stream, "id"), "funding.id", UINT32_MAX));
                const uint32_t numerator = static_cast<uint32_t>(Natural(Field(*stream, "numerator"), "funding.numerator", UINT32_MAX));
                const uint32_t expected = old_group ? (id == 0 ? 7 : id == 1 ? 5 : id == 2 ? 8 : 0) :
                    (id == 2 ? 8 : id == 3 ? 12 : 0);
                if (expected == 0 || numerator != expected || !Field(*stream, "recipients").isArray())
                    throw WireError("unsupported funding stream rate or recipients");
                const UniValue& recipients = Field(*stream, "recipients");
                if (id == 3) {
                    if (old_group || recipients.size() != 1)
                        throw WireError("deferred stream must be its singleton NU6 or NU6.1 recipient");
                    CheckRecipient(recipients[0]);
                    if (String(Field(recipients[0], "kind"), "recipient.kind") != "deferred")
                        throw WireError("deferred stream recipient must be deferred");
                    continue;
                }
                const int64_t start_period = address_period(group.start);
                const int64_t end_period = address_period(group.end - 1);
                if (start_period > end_period ||
                    uint64_t(recipients.size()) < uint64_t(end_period - start_period + 1))
                    throw WireError("funding recipient table does not cover its stream range");
                for (size_t i = 0; i < recipients.size(); ++i) {
                    CheckRecipient(recipients[i]);
                    if (String(Field(recipients[i], "kind"), "recipient.kind") == "deferred")
                        throw WireError("deferred recipient belongs only in its singleton stream");
                }
            }
            if (old_group) {
                if (!group.ids[0] || !group.ids[1] || !group.ids[2])
                    throw WireError("Canopy group lacks required receiver");
            } else if (!group.ids[2] || !group.ids[3]) {
                throw WireError("NU6 or NU6.1 group lacks Major Grants or deferred receiver");
            }
        }
    }
    static Profile Load(const std::string& path) {
        Profile profile;
        profile.raw = ReadBytes(path);
        profile.sha256 = Sha256(profile.raw);
        const std::string json(profile.raw.begin(), profile.raw.end());
        if (!profile.document.read(json) || !profile.document.isObject()) throw WireError("profile is not a JSON object");
        RequireKeys(profile.document, {"consensus", "network", "parameters", "profileId", "schemaVersion", "sources"});
        if (Natural(Field(profile.document, "schemaVersion"), "profile.schemaVersion", 2) != 2)
            throw WireError("unsupported profile schemaVersion");
        profile.id = String(Field(profile.document, "profileId"), "profile.profileId");
        if (profile.id.empty() || profile.id.size() > 128) throw WireError("invalid profile identity");
        for (char ch : profile.id) if (!((ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9') || ch == '-' || ch == '_')) throw WireError("invalid profile identity");
        RequireKeys(Field(profile.document, "network"), {"addressNetwork", "kind", "magic", "name", "zebraCompatible"});
        profile.network_kind = String(Field(profile.document["network"], "kind"), "network.kind");
        profile.address_network = String(Field(profile.document["network"], "addressNetwork"), "network.addressNetwork");
        if ((profile.network_kind != "mainnet" && profile.network_kind != "configured_regtest") ||
            (profile.address_network != "mainnet" && profile.address_network != "testnet"))
            throw WireError("unsupported profile network");
        if (!LowerHex(String(Field(profile.document["network"], "magic"), "network.magic"), 4))
            throw WireError("network.magic must be 8 lowercase hex characters");
        const std::string network_name = String(Field(profile.document["network"], "name"), "network.name");
        if (network_name.empty()) throw WireError("network.name is empty");
        (void)Bool(Field(profile.document["network"], "zebraCompatible"), "network.zebraCompatible");
        const UniValue& consensus = Field(profile.document, "consensus");
        std::set<std::string> consensus_keys = {"activations", "exceptions", "genesis", "pow", "subsidy"};
        if (consensus.exists("orchardRestrictionStart")) consensus_keys.insert("orchardRestrictionStart");
        if (consensus.exists("nu7")) consensus_keys.insert("nu7");
        RequireKeys(consensus, consensus_keys);
        const UniValue& genesis = Field(consensus, "genesis");
        RequireKeys(genesis, {"blockHash", "emptySaplingFrontier", "emptySaplingRoot", "emptySproutFrontier", "emptySproutRoot", "rawHex", "rawSha256"});
        CheckStringHex(genesis, "blockHash", 32); CheckStringHex(genesis, "rawSha256", 32);
        const std::vector<unsigned char> genesis_raw = HexBytes(Field(genesis, "rawHex"), "genesis.rawHex", kMaxRawBlock, false);
        if (Sha256(genesis_raw) != String(Field(genesis, "rawSha256"), "genesis.rawSha256")) throw WireError("profile genesis raw SHA-256 does not match its bytes");
        CheckStringHex(genesis, "emptySproutRoot", 32); CheckStringHex(genesis, "emptySaplingRoot", 32);
        if (String(Field(genesis, "emptySproutFrontier"), "genesis.emptySproutFrontier") != "000000" ||
            String(Field(genesis, "emptySaplingFrontier"), "genesis.emptySaplingFrontier") != "000000")
            throw WireError("profile empty tree frontiers must use canonical CDataStream encoding");
        (void)HexBytes(Field(genesis, "emptySaplingFrontier"), "genesis.emptySaplingFrontier", 4096, false);
        const UniValue& activations = Field(consensus, "activations");
        std::set<std::string> activation_keys = {"blossom", "canopy", "heartwood", "nu5", "overwinter", "sapling"};
        for (const char* name : {"nu6", "nu6_1", "nu6_2", "nu6_3", "nu7"})
            if (activations.exists(name)) activation_keys.insert(name);
        // The pre-NU5 providers bind the same full profile as the worker.
        // NU8 is cutoff metadata here, never a source network upgrade.
        if (activations.exists("nu8")) activation_keys.insert("nu8");
        RequireKeys(activations, activation_keys);
        uint32_t previous_activation = 0;
        bool disabled_activation = false;
        for (const char* name : {"overwinter", "sapling", "blossom", "heartwood", "canopy", "nu5"}) {
            const UniValue& activation = Field(activations, name);
            if (activation.isNull()) { disabled_activation = true; continue; }
            const uint32_t height = static_cast<uint32_t>(Natural(activation, name, UINT32_MAX));
            if (disabled_activation || height == 0 || height <= previous_activation)
                throw WireError("activation heights are not source ordered");
            previous_activation = height;
        }
        uint32_t later_heights[5] = {0, 0, 0, 0, 0};
        bool later_scheduled[5] = {false, false, false, false, false};
        const char* later_names[5] = {"nu6", "nu6_1", "nu6_2", "nu6_3", "nu7"};
        for (size_t i = 0; i < 5; ++i) {
            const char* name = later_names[i];
            const bool scheduled = activations.exists(name) && !Field(activations, name).isNull();
            if (!scheduled) { disabled_activation = true; continue; }
            const uint32_t height = static_cast<uint32_t>(Natural(Field(activations, name), name, UINT32_MAX));
            if (disabled_activation || height == 0 || height <= previous_activation)
                throw WireError("activation heights are not source ordered");
            previous_activation = height;
            later_scheduled[i] = true;
            later_heights[i] = height;
        }
        const bool supports_nu5 = !Field(activations, "nu5").isNull();
        const bool supports_nu6 = later_scheduled[0];
        const bool supports_nu6_1 = later_scheduled[1];
        const bool supports_nu6_2 = later_scheduled[2];
        const bool supports_nu6_3 = later_scheduled[3];
        const bool supports_nu7 = later_scheduled[4];
        if (activations.exists("nu8") && !Field(activations, "nu8").isNull()) {
            const uint64_t cutoff = Natural(Field(activations, "nu8"), "nu8", UINT32_MAX);
            if (!supports_nu7 || cutoff <= later_heights[4])
                throw WireError("NU8 cutoff requires a strictly earlier NU7 activation");
        }
        uint32_t selected_nu7_height = 0;
        if (consensus.exists("nu7") && !Field(consensus, "nu7").isNull()) {
            if (!supports_nu7) throw WireError("NU7 parameters require an activation height");
            const UniValue& nu7 = Field(consensus, "nu7");
            RequireKeys(nu7, {"initialNsmValueBalance", "nsmReissuanceHeight"});
            selected_nu7_height = later_heights[4];
            (void)Natural(Field(nu7, "initialNsmValueBalance"), "nu7.initialNsmValueBalance", 2100000000000000LL);
            if (Natural(Field(nu7, "nsmReissuanceHeight"), "nu7.nsmReissuanceHeight", 499999999) < selected_nu7_height)
                throw WireError("NSM reissuance precedes NU7 activation");
        }
        if (supports_nu5 != supports_nu6) throw WireError("NU5 requires a later NU6 stopping height");
        if (profile.Mainnet()) {
            if (!supports_nu6_1 || !supports_nu6_2 || !supports_nu6_3 || !supports_nu7)
                throw WireError("Mainnet profile must explicitly schedule published later activations");
            if (later_heights[3] != 3428143)
                throw WireError("Mainnet profile NU6.3 activation differs from published height");
            if (later_heights[4] != 3543405)
                throw WireError("Mainnet profile NU7 activation differs from published height");
        }
        if (consensus.exists("orchardRestrictionStart")) {
            const uint32_t start = static_cast<uint32_t>(Natural(Field(consensus, "orchardRestrictionStart"), "orchardRestrictionStart", UINT32_MAX));
            if (!supports_nu6_1 || start < later_heights[1] ||
                (supports_nu6_2 && start >= later_heights[2]))
                throw WireError("Orchard restriction start is outside the NU6.1 interval");
        }
        const UniValue& pow = Field(consensus, "pow");
        RequireKeys(pow, {"averagingWindow", "equihashK", "equihashN", "maxAdjustDown", "maxAdjustUp", "minDifficultyAfterParentHeight", "noRetargeting", "postBlossomSpacing", "powLimit", "preBlossomSpacing"});
        const uint32_t equihash_n = static_cast<uint32_t>(Natural(Field(pow, "equihashN"), "pow.equihashN", UINT32_MAX));
        const uint32_t equihash_k = static_cast<uint32_t>(Natural(Field(pow, "equihashK"), "pow.equihashK", UINT32_MAX));
        if (!((equihash_n == 48 && equihash_k == 5) || (equihash_n == 200 && equihash_k == 9))) throw WireError("unsupported Equihash parameter domain");
        CheckStringHex(pow, "powLimit", 32);
        const uint32_t averaging_window = static_cast<uint32_t>(Natural(Field(pow, "averagingWindow"), "pow.averagingWindow", UINT32_MAX));
        if (averaging_window != 17 || Natural(Field(pow, "preBlossomSpacing"), "pow.preBlossomSpacing", UINT32_MAX) != 150 ||
            Natural(Field(pow, "postBlossomSpacing"), "pow.postBlossomSpacing", UINT32_MAX) != 75 ||
            Natural(Field(pow, "maxAdjustUp"), "pow.maxAdjustUp", UINT32_MAX) >= 100 ||
            Natural(Field(pow, "maxAdjustDown"), "pow.maxAdjustDown", UINT32_MAX) > 1000)
            throw WireError("unsupported source proof-of-work parameters");
        const std::vector<unsigned char> pow_limit = HexBytes(Field(pow, "powLimit"), "pow.powLimit", 32, false);
        bool nonzero_pow_limit = false; uint64_t carry = 0;
        for (std::vector<unsigned char>::const_reverse_iterator it = pow_limit.rbegin(); it != pow_limit.rend(); ++it) {
            const uint64_t product = static_cast<uint64_t>(*it) * averaging_window + carry; carry = product >> 8; nonzero_pow_limit = nonzero_pow_limit || (*it != 0);
        }
        if (!nonzero_pow_limit || carry != 0) throw WireError("invalid source proof-of-work limit");
        CheckNullableHeight(pow, "minDifficultyAfterParentHeight"); (void)Bool(Field(pow, "noRetargeting"), "pow.noRetargeting");
        const UniValue& subsidy = Field(consensus, "subsidy");
        std::set<std::string> subsidy_keys = {"coinbaseMaturity", "coinbaseMustBeShielded", "founders", "fundingPeriodLength", "fundingStreams", "maxMoney", "maxSubsidy", "postBlossomHalvingInterval", "preBlossomHalvingInterval", "slowStartInterval"};
        if (subsidy.exists("lockboxDisbursements")) subsidy_keys.insert("lockboxDisbursements");
        RequireKeys(subsidy, subsidy_keys);
        if (Integer(Field(subsidy, "maxMoney"), "subsidy.maxMoney") != 2100000000000000LL ||
            Integer(Field(subsidy, "maxSubsidy"), "subsidy.maxSubsidy") != 1250000000LL)
            throw WireError("unsupported source monetary constants");
        const uint32_t slow_start = static_cast<uint32_t>(Natural(Field(subsidy, "slowStartInterval"), "subsidy.slowStartInterval", UINT32_MAX));
        const uint32_t pre_halving = static_cast<uint32_t>(Natural(Field(subsidy, "preBlossomHalvingInterval"), "subsidy.preBlossomHalvingInterval", UINT32_MAX));
        const uint32_t post_halving = static_cast<uint32_t>(Natural(Field(subsidy, "postBlossomHalvingInterval"), "subsidy.postBlossomHalvingInterval", UINT32_MAX));
        const uint32_t maturity = static_cast<uint32_t>(Natural(Field(subsidy, "coinbaseMaturity"), "subsidy.coinbaseMaturity", UINT32_MAX));
        const uint32_t funding_period = static_cast<uint32_t>(Natural(Field(subsidy, "fundingPeriodLength"), "subsidy.fundingPeriodLength", UINT32_MAX));
        if ((slow_start != 0 && slow_start < 2) || pre_halving == 0 || post_halving == 0 || maturity != 100) throw WireError("unsupported source subsidy schedule");
        (void)Bool(Field(subsidy, "coinbaseMustBeShielded"), "subsidy.coinbaseMustBeShielded");
        CheckLockboxDisbursements(subsidy, supports_nu6_1);
        if (!Field(subsidy, "founders").isArray() || subsidy["founders"].size() > 256) throw WireError("subsidy arrays outside source bounds");
        for (size_t i = 0; i < subsidy["founders"].size(); ++i) {
            const UniValue& founder = subsidy["founders"][i]; RequireKeys(founder, {"address", "scriptPubKey"});
            if (String(Field(founder, "address"), "founder.address").empty()) throw WireError("founder address is empty");
            (void)HexBytes(Field(founder, "scriptPubKey"), "founder.scriptPubKey", 10000, false);
        }
        CheckFundingStreams(subsidy, activations, funding_period, slow_start, pre_halving, post_halving, selected_nu7_height);
        const UniValue& exceptions = Field(consensus, "exceptions");
        RequireKeys(exceptions, {"localFutureSeconds", "mtpFutureFirstHeight", "mtpFutureSeconds", "sproutBalanceCheckpoint", "zip209Enabled"});
        if (Natural(Field(exceptions, "localFutureSeconds"), "exceptions.localFutureSeconds", UINT32_MAX) != 7200 ||
            Natural(Field(exceptions, "mtpFutureSeconds"), "exceptions.mtpFutureSeconds", UINT32_MAX) != 5400)
            throw WireError("unsupported source future-time constants");
        CheckNullableHeight(exceptions, "mtpFutureFirstHeight"); (void)Bool(Field(exceptions, "zip209Enabled"), "exceptions.zip209Enabled");
        const UniValue& checkpoint = Field(exceptions, "sproutBalanceCheckpoint");
        if (!checkpoint.isNull()) {
            RequireKeys(checkpoint, {"blockHash", "height", "value"}); CheckStringHex(checkpoint, "blockHash", 32);
            Natural(Field(checkpoint, "height"), "checkpoint.height", UINT32_MAX);
            const int64_t value = Integer(Field(checkpoint, "value"), "checkpoint.value");
            if (value < 0 || value > 2100000000000000LL) throw WireError("Sprout checkpoint value outside source domain");
        }
        if (profile.network_kind == "mainnet" && (profile.address_network != "mainnet" || !Bool(Field(profile.document["network"], "zebraCompatible"), "network.zebraCompatible") || equihash_n != 200 || equihash_k != 9))
            throw WireError("Mainnet profile identity does not retain source routing");
        if (!Field(profile.document, "sources").isArray() || !Field(profile.document, "parameters").isArray()) throw WireError("sources and parameters must be arrays");
        std::set<std::string> roles;
        bool phgr = false, historical = false, canopy = false;
        for (size_t i = 0; i < profile.document["sources"].size(); ++i) {
            const UniValue& source = profile.document["sources"][i]; RequireKeys(source, {"archiveSha256", "revision", "role"}); CheckStringHex(source, "archiveSha256", 32);
            const std::string role = String(Field(source, "role"), "source.role"); const std::string revision = String(Field(source, "revision"), "source.revision");
            if (!LowerHex(revision, 20) || !roles.insert(role).second) throw WireError("invalid or duplicate profile source");
            phgr = phgr || (role == "phgr" && revision == "0512e9eb00f97172346e0fac854625d59771e4f7");
            historical = historical || (role == "historical" && revision == "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d");
            canopy = canopy || (role == "canopy" && revision == "534549fe6b4c851b4785515fd03380cbea9e1a23");
        }
        if (!phgr || !historical || !canopy) throw WireError("profile lacks required pinned source roles");
        std::set<std::string> parameter_names;
        for (size_t i = 0; i < profile.document["parameters"].size(); ++i) {
            const UniValue& parameter = profile.document["parameters"][i]; RequireKeys(parameter, {"bytes", "name", "role", "sha256"});
            ParameterFile item = {String(Field(parameter, "name"), "parameter.name"), String(Field(parameter, "sha256"), "parameter.sha256"), Natural(Field(parameter, "bytes"), "parameter.bytes", UINT64_MAX), String(Field(parameter, "role"), "parameter.role")};
            if (item.name.empty() || item.name == "." || item.name == ".." || item.name.find('/') != std::string::npos || item.name.find('\\') != std::string::npos || !LowerHex(item.sha256, 32) || item.bytes == 0 || item.role.empty() || !parameter_names.insert(item.name).second) throw WireError("unsafe or duplicate parameter declaration");
            profile.parameters.push_back(item);
        }
        for (const char* name : {"sprout-verifying.key", "sprout-proving.key", "sapling-spend.params", "sapling-output.params", "sprout-groth16.params"})
            if (!parameter_names.count(name)) throw WireError(std::string("profile lacks required parameter: ") + name);
        return profile;
    }

    boost::filesystem::path ParameterPath(const boost::filesystem::path& directory, const std::string& name) const {
        for (const ParameterFile& entry : parameters) if (entry.name == name) {
            const boost::filesystem::path path = directory / entry.name;
            if (!boost::filesystem::is_regular_file(path) || boost::filesystem::file_size(path) != entry.bytes || FileSha256(path) != entry.sha256)
                throw WireError("profile parameter identity mismatch: " + entry.name);
            return path;
        }
        throw WireError("profile does not declare required parameter: " + name);
    }
};

inline UniValue Reply(const std::string& outcome) { UniValue out(UniValue::VOBJ); out.pushKV("schemaVersion", Number(2)); out.pushKV("outcome", outcome); return out; }
inline UniValue Operational(const std::string& code) { UniValue out = Reply("operational"); out.pushKV("code", code); return out; }

struct BoundedLine { bool got = false; bool terminated = false; bool too_long = false; };
inline BoundedLine ReadBoundedLine(std::string& line) {
    BoundedLine result; line.clear();
    for (;;) { const int next = std::cin.get(); if (next == EOF) { result.got = !line.empty() || result.too_long; return result; } result.got = true; if (next == '\n') { result.terminated = true; return result; } if (result.too_long) continue; if (line.size() == kMaxLine) { result.too_long = true; continue; } line.push_back(static_cast<char>(next)); }
}
inline void RequireSchema(const UniValue& request) {
    if (!request.exists("schemaVersion") || Natural(request["schemaVersion"], "schemaVersion", 2) != 2) throw WireError("unsupported schemaVersion");
}
inline void WriteFile(const boost::filesystem::path& path, const std::vector<unsigned char>& bytes) {
    std::ofstream output(path.string(), std::ios::binary | std::ios::trunc); if (!output) throw WireError("could not open output " + path.string());
    if (!bytes.empty()) output.write(reinterpret_cast<const char*>(bytes.data()), bytes.size()); if (!output) throw WireError("could not write output " + path.string());
}
inline void WriteText(const boost::filesystem::path& path, const std::string& text) { WriteFile(path, std::vector<unsigned char>(text.begin(), text.end())); }

} // namespace historical_eras
#endif
