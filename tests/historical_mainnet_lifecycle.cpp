#include <cstdint>
#include <cstdio>
#include <initializer_list>

#include "chainparams.h"
#include "deprecation.h"
#include "init.h"
#include "main.h"
#include "noui.h"
#include "util.h"

int main(int argc, char** argv) {
    if (argc != 2) {
        std::fprintf(stderr, "usage: historical_mainnet_lifecycle SCRATCH_DIR\n");
        return 2;
    }
    constexpr int warning = 1157396;
    constexpr int expiry = 1173524;
    static_assert(expiry == DEPRECATION_HEIGHT && warning == expiry - DEPRECATION_WARN_LIMIT,
                  "test must use the pinned zcashd Mainnet release schedule");
    SelectParams("main");

    // No UI slots yet: a Mainnet replay must neither need them for the release
    // advisory nor request shutdown when the same pinned release expires.
    for (int height : {warning - 1, warning, warning + 1, expiry - 1, expiry, expiry + 1}) {
        EnforceNodeDeprecation(height, false, false);
        if (ShutdownRequested()) {
            std::fprintf(stderr, "offline reference requested release shutdown at height %d\n", height);
            return 1;
        }
    }

    // Exercise the SDK's actual fatal I/O path without filling a filesystem.
    // The offline release policy must not suppress a real shutdown request.
    noui_connect();
    mapArgs["-datadir"] = argv[1];
    if (CheckDiskSpace(std::uint64_t{1} << 62) || !ShutdownRequested()) {
        std::fprintf(stderr, "pinned zcashd did not report and stop for insufficient disk space\n");
        return 1;
    }
}
