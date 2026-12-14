// No compression or signed skeletons. Generate raw words by inverse reductions
// as in §6 of Cohen-Rider, Riehl and Hu (arXiv:2612.00880v1).
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Symbol = std::uint8_t;
using Word = std::vector<Symbol>;
constexpr int limit = 14;
using Key = std::array<std::uint64_t, 2>;
static_assert(limit <= 15);

// Each word in any one set has a known fixed length. A symbol takes 4 bits.
// The complete key is compared on lookup. A hash collision cannot merge words.
struct Hash {
    std::size_t operator()(const Key &k) const noexcept {
        std::uint64_t v = k[0] + 0x9e3779b97f4a7c15ULL * k[1];
        v = (v ^ (v >> 30)) * 0xbf58476d1ce4e5b9ULL;
        v = (v ^ (v >> 27)) * 0x94d049bb133111ebULL;
        return v ^ (v >> 31);
    }
};
using Set = std::unordered_set<Key, Hash>;

Word decode(const Key &key, int n) {
    Word w(2 * n);
    for (int i = 0; i < 2 * n; i++)
        w[i] = (key[i / 16] >> (4 * (i % 16))) & 15U;
    return w;
}

void insert_both(const Word &w, int n, Set &dest) {
    const int len = static_cast<int>(w.size());
    const int old = len / 2;
    const int extra = n - old;
    if (extra <= 0 || n > limit)
        throw std::logic_error("Invalid insertion size");
    for (int a = 0; a <= len; ++a)
        for (int b = a; b <= len; ++b) {
            for (int reverse = 0; reverse <= (extra > 1); ++reverse) {
                std::array<Symbol, 16> labels{};
                Symbol count = 0;
                int at = 0;
                Key k{0, 0};
                auto emit = [&](int x) {
                    if (x <= 0 || x > limit || at >= 2 * n)
                        throw std::logic_error("Out-of-range label or position");
                    if (!labels[x])
                        labels[x] = ++count;
                    k[at / 16] |= std::uint64_t(labels[x]) << (4 * (at % 16));
                    ++at;
                };
                for (int i = 0; i < a; ++i)
                    emit(w[i]);
                for (int i = 1; i <= extra; ++i)
                    emit(old + i);
                for (int i = a; i < b; ++i)
                    emit(w[i]);
                for (int i = 1; i <= extra; ++i)
                    emit(reverse ? n + 1 - i : old + i);
                for (int i = b; i < len; ++i)
                    emit(w[i]);
                if (at != 2 * n || count != n)
                    throw std::logic_error("Encoding failure");
                dest.insert(k);
            }
        }
}

int main() {
    std::array<Set, limit + 1> once, twice;
    for (int n = 1; n <= limit; n++) {
        insert_both({}, n, once[n]);
        for (int m = 1; m < n; ++m)
            for (const auto &key : once[m])
                insert_both(decode(key, m), n, twice[n]);
        for (const auto &key : once[n])
            twice[n].erase(key);
    }
    for (int n = 1; n <= limit; n++) {
        int row;
        std::size_t a, b;
        if (!(std::cin >> row >> a >> b) || row != n)
            throw std::runtime_error("Missing row");
        Set three;
        three.reserve(b);
        for (int m = 1; m < n; m++)
            for (const auto &key : twice[m])
                insert_both(decode(key, m), n, three);
        for (const auto &key : once[n])
            three.erase(key);
        for (const auto &key : twice[n])
            three.erase(key);
        if (a != twice[n].size() || b != three.size())
            throw std::runtime_error("Raw insertion mismatch at n=" + std::to_string(n));
    }
    std::string extra;
    if (std::cin >> extra)
        throw std::runtime_error("Unexpected input");
    std::cout << "Direct insertion matched both counts through n=" << limit << ".\n";
}
