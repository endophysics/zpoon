// Link against the two pinned, unmodified zcashd script.cpp/script.h pairs.
#include "script.h"
#include <iostream>
#include <sstream>

static CScript script(const std::string& hex) {
    if (hex.size() % 2) throw std::invalid_argument("odd hex");
    CScript result;
    for (size_t i = 0; i < hex.size(); i += 2) {
        const auto digit = [](char c) -> unsigned {
            if ('0' <= c && c <= '9') return c - '0';
            if ('a' <= c && c <= 'f') return c - 'a' + 10;
            throw std::invalid_argument("bad hex");
        };
        result.push_back(16 * digit(hex[i]) + digit(hex[i + 1]));
    }
    return result;
}

int main() {
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream input(line);
        std::string id, unlock, lock;
        if (!std::getline(input, id, ':') || !std::getline(input, unlock, ':') ||
            !std::getline(input, lock)) return 1;
        const auto s = script(unlock), previous = script(lock);
        std::cout << id << ' ' << s.GetSigOpCount(false) << ' ' << s.GetSigOpCount(true)
                  << ' ' << (previous.IsPayToScriptHash() ? previous.GetSigOpCount(s) : 0) << '\n';
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
