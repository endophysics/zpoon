#include "util.h"

#include <iostream>

// The full node's debug.log configuration is not part of this provider. Keep
// pinned validation diagnostics on stderr so stdout remains the job protocol.
bool LogAcceptCategory(const char*) { return true; }
int LogPrintStr(const std::string& text) {
    std::cerr << text;
    return static_cast<int>(text.size());
}
