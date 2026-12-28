// Standalone observation of unmodified pinned zcashd Sprout tree code.
// This neither invokes an SDK's block adapter nor verifies authorization.
#include "streams.h"
#include "zcash/IncrementalMerkleTree.hpp"
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
unsigned digit(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('a' <= c && c <= 'f') return c - 'a' + 10;
    throw std::invalid_argument("invalid hex digit");
}
std::vector<unsigned char> bytes(const std::string& text) {
    std::vector<unsigned char> out;
    if (text.size() % 2) throw std::invalid_argument("odd hex width");
    out.reserve(text.size() / 2);
    for (size_t i = 0; i < text.size(); i += 2) out.push_back(16 * digit(text[i]) + digit(text[i + 1]));
    return out;
}
void print(const unsigned char* begin, const unsigned char* end) {
    const char* hex = "0123456789abcdef";
    while (begin != end) {
        std::cout << hex[*begin >> 4] << hex[*begin & 15];
        ++begin;
    }
}
uint256 node() {
    std::string text;
    if (!(std::cin >> text)) throw std::invalid_argument("missing node");
    return uint256(bytes(text));
}
}

int main() {
    // Use the ordinary CDataStream, not a reconstruction of its serializer.
    std::string op, raw;
    while (std::cin >> op) {
        if (op == "compress") {
            const auto left = node(), right = node();
            const auto output = libzcash::SHA256Compress::combine(left, right, 0);
            print(output.begin(), output.end());
            std::cout << '\n';
            continue;
        }
        unsigned n;
        if (op != "append" || !(std::cin >> raw >> n) || n > 1024) return 2;
        std::vector<uint256> leaves;
        for (unsigned i = 0; i < n; ++i) leaves.push_back(node());
        try {
            CDataStream stream(bytes(raw), SER_NETWORK, 0);
            SproutMerkleTree tree;
            stream >> tree;
            if (!stream.empty()) throw std::ios_base::failure("trailing bytes");
            for (const auto& leaf : leaves) tree.append(leaf);
            CDataStream out(SER_NETWORK, 0);
            out << tree;
            std::cout << tree.size() << ' ' << tree.root().GetHex() << ' ';
            std::vector<unsigned char> serialized(out.begin(), out.end());
            print(serialized.data(), serialized.data() + serialized.size());
            std::cout << '\n';
        } catch (const std::ios_base::failure& error) {
            std::cout << "codec " << error.what() << '\n';
        } catch (const std::runtime_error& error) {
            std::cout << "append " << error.what() << '\n';
        }
    }
    return std::cin.eof() ? 0 : 2;
}
