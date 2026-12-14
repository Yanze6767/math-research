// Direct enumeration of the pairings in OEIS A060963, grouped by length set.
// No determinant, recurrence, reflection quotient or modular pruning is used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::uint32_t;
using Count = std::uint64_t;
constexpr int last = 11;
// Nordh, arXiv:math/0506155v1, Tables 2 and 4, plus the empty matching.
constexpr std::array<Count, last + 1> totals{1,   1,    1,     5,      29,       145,
                                             957, 8397, 85169, 944221, 11639417, 160699437};
constexpr std::array<int, last + 1> realizable{1,   1,   1,    3,    11,    35,
                                               114, 407, 1486, 5414, 19923, 74230};
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr Mask low(Mask m) { return m & (Mask{0} - m); }

void enumerate(Mask free, Mask used, std::vector<Count> &counts) {
    if (free == 0) {
        ++counts[used >> 1]; // Bit zero is unused.
        return;
    }
    const auto first = std::bitset<32>(low(free) - 1).count();
    free ^= bit(first);
    // After shifting by first, possible partners are indexed by distance.
    for (Mask options = (free >> first) & ~used; options; options ^= low(options)) {
        Mask distance = low(options);
        enumerate(free ^ (distance << first), used | distance, counts);
    }
}

void check(int n) {
    std::vector<Count> counts(bit(std::max(0, 2 * n - 1)));
    enumerate(bit(2 * n) - 1, 0, counts);
    Count total = 0;
    int sets = 0, realized = 0;
    std::array<int, 4> residues{};
    for (Mask key = 0; key < counts.size(); ++key) {
        const Count count = counts[key];
        total += count;
        if (std::bitset<32>(key).count() != static_cast<unsigned>(n)) {
            if (count)
                throw std::logic_error("invalid set size");
            continue;
        }
        ++sets;
        realized += count > 0;
        ++residues[count % 4];
        std::vector<int> even, missing;
        for (int k = 1; k <= n; ++k) {
            if (key & bit(2 * k - 1))
                even.push_back(k);
            if (!(key & bit(2 * k - 2)))
                missing.push_back(k);
        }
        unsigned expected = 0;
        if (even.empty()) {
            if (count != 1)
                throw std::logic_error("nested pairing");
            expected = 1;
        }
        if (even.size() == 2) {
            const int i = even[0], j = even[1], a = missing.at(0), b = missing.at(1), t = b - j;
            if (t > 0 && (a == t + i || a == (i < t ? t - i : i + 1 - t)))
                expected = 2;
        }
        if (count % 4 != expected) {
            std::cerr << "n=" << n << " set mask=" << key << " count=" << count << '\n';
            throw std::logic_error("wrong residue");
        }
    }
    if (total != totals[n] || realized != realizable[n] || total % 4 != 1 ||
        residues[2] != n * (n - 1) * (n - 2) / 3)
        throw std::logic_error("wrong total or number of classes");
    std::cout << n << " " << total << " " << sets << " " << realized;
    for (int frequency : residues)
        std::cout << " " << frequency;
    std::cout << std::endl;
}
} // namespace
int main() {
    std::cout << "n sequences sets realized mod0 mod1 mod2 mod3\n";
    for (int n = 0; n <= last; ++n)
        check(n);
}
