#include <cstdio>

#include "chainparams.h"
#include "deprecation.h"

// This definition is linked only into the standalone historical adapter, not
// zcashd. Its static SDK supplies the consensus path but not the node's
// release-expiry behavior: an offline oracle must outlive the pinned release.
void EnforceNodeDeprecation(int height, bool force_logging, bool) {
    constexpr int warning_height = DEPRECATION_HEIGHT - DEPRECATION_WARN_LIMIT;
    if (height != warning_height && height != DEPRECATION_HEIGHT &&
        !(force_logging && height >= warning_height)) return;
    if (Params().NetworkIDString() != "main") return;

    std::fprintf(stderr, "historical-era-modern: pinned zcashd release expires at height %d; "
                         "offline replay continues (tip %d)\n", DEPRECATION_HEIGHT, height);
}
