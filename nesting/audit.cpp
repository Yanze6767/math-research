// Arredondo, Properties of Graphs Used to Model DNA Recombination (2014),
// Definitions 3.4--3.9. Exhaustive dynamic programming on restricted words.
// This program uses no graph characterization and needs no SAT solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = std::uint32_t;
constexpr int capacity = 20;

Mask bit(int letter) { return Mask{1} << letter; }

int validate(const std::string &word) {
    if (word.empty() || word.size() % 2 != 0 || word.size() > 2 * capacity)
        throw std::invalid_argument("Invalid word length");
    const int n = static_cast<int>(word.size() / 2);
    std::array<int, capacity> counts{};
    for (char c : word) {
        if (c < 'A' || c >= 'A' + n)
            throw std::invalid_argument("Invalid letter");
        ++counts[c - 'A'];
    }
    if (!std::all_of(counts.begin(), counts.begin() + n, [](int k) { return k == 2; }))
        throw std::invalid_argument("Expected two occurrences of each letter");
    return n;
}

// The union of all blocks equals the union of all maximal blocks. Test
// contiguity in this restriction, before deleting anything in the round.
Mask round_mask(const std::array<int, 2 * capacity> &w, int length) {
    Mask removed = 0;
    for (int i = 0; i < length; ++i) {
        Mask first_half = 0;
        for (int h = 1; i + 2 * h <= length; ++h) {
            const Mask next = bit(w[i + h - 1]);
            if (first_half & next)
                break;
            first_half |= next;
            bool repeat = true, ret = true;
            for (int j = 0; j < h && (repeat || ret); ++j) {
                repeat &= w[i + j] == w[i + h + j];
                ret &= w[i + j] == w[i + 2 * h - 1 - j];
            }
            if (repeat || ret)
                removed |= first_half;
        }
    }
    return removed;
}

void audit(const std::string &word, int expected) {
    const int n = validate(word);
    std::vector<int> cost(bit(n), 0);
    std::array<int, capacity + 1> savings{};
    ++savings[0]; // the empty restriction
    for (Mask s = 1; s < bit(n); ++s) {
        std::array<int, 2 * capacity> w;
        int length = 0;
        for (char c : word)
            if (s & bit(c - 'A'))
                w[length++] = c - 'A';
        const Mask removed = round_mask(w, length);
        int best = length / 2;
        if (removed != 0)
            best = std::min(best, 1 + cost[s ^ removed]);
        // A single deletion can always be used, even if a round is available.
        for (Mask t = s; t != 0; t &= t - 1) {
            const Mask u = t & (-t);
            best = std::min(best, 1 + cost[s ^ u]);
        }
        cost[s] = best;
        ++savings[length / 2 - best];
    }
    if (cost.back() != expected)
        throw std::runtime_error("Unexpected index");
    std::cout << "Exact reductions: size " << n << ", index " << cost.back()
              << ", restrictions " << cost.size() << ", savings histogram";
    for (int j = 0; j <= n; ++j)
        if (savings[j])
            std::cout << " " << j << "=" << savings[j];
    std::cout << "\n";
}
} // namespace

int main() {
    int expected = 0, records = 0;
    std::string word;
    while (std::cin >> word) {
        if (!(std::cin >> expected))
            throw std::runtime_error("Missing expected index");
        audit(word, expected);
        ++records;
    }
    if (records != 3)
        throw std::runtime_error("Expected three test words");
}
