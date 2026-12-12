#include "adapter_common.hpp"
#include "consensus/upgrades.h"
#include "primitives/transaction.h"
#include "script/interpreter.h"
#include "streams.h"
#include "version.h"

namespace {
using namespace historical_eras;
#include "legacy_script_job.hpp"
}

int main() {
    std::string line;
    Consensus::Params consensus{};
    for (auto& upgrade : consensus.vUpgrades) upgrade.nActivationHeight = Consensus::NetworkUpgrade::NO_ACTIVATION_HEIGHT;
    consensus.vUpgrades[Consensus::BASE_SPROUT].nActivationHeight = Consensus::NetworkUpgrade::ALWAYS_ACTIVE;
    while (std::getline(std::cin, line)) {
        try {
            UniValue request;
            if (!request.read(line)) throw WireError("invalid request");
            RequireKeys(request, {"job", "transaction"});
            const auto raw = HexBytes(Field(request, "transaction"), "transaction", 1000000, false);
            CDataStream stream(raw, SER_NETWORK, PROTOCOL_VERSION);
            CTransaction tx;
            stream >> tx;
            if (!stream.empty()) throw WireError("transaction trailing bytes");
            const UniValue& job = Field(request, "job");
            const auto height = Natural(Field(job, "height"), "height", INT32_MAX);
            std::cout << LegacyScriptJob(job, tx, height, consensus).write() << std::endl;
        } catch (const std::exception& e) {
            std::cerr << e.what() << std::endl;
            return 1;
        }
    }
}
