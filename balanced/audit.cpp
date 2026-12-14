// Face walks on the actual rigid graph, without open ports or a transfer table.
// Rotations use the dart convention of Wang (2026, v2.0), Section 2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int limit = 21;
using Word = std::vector<int>;
using Cycle = std::array<int, 4>;
using Count = std::array<unsigned, limit + 1>;

void require(bool ok) {
    if (!ok)
        throw std::runtime_error("A spectrum check failed");
}

struct Graph {
    int n;
    std::array<Cycle, limit> rot{};

    explicit Graph(const Word &w) : n(static_cast<int>(w.size() / 2)) {
        require(n > 0 && n <= limit && w.size() == 2u * n);
        std::array<int, limit> visits{};
        for (int i = 0; i < 2 * n; ++i) {
            int j = w[i];
            require(j >= 0 && j < n);
            const int pass = visits[j]++;
            require(pass < 2);
            rot[j][pass] = (2 * i + 4 * n - 1) % (4 * n);
            rot[j][pass + 2] = 2 * i;
        }
        for (int j = 0; j < n; ++j)
            require(visits[j] == 2);
    }

    int genus(unsigned mask) const {
        std::array<int, 4 * limit> face;
        for (int i = 0; i < n; ++i) {
            const auto &v = rot[i];
            const int step = (mask >> i) & 1u ? 3 : 1;
            for (int j = 0; j < 4; ++j)
                face[v[j] ^ 1] = v[(j + step) % 4];
        }
        int b = 0;
        for (int j = 0; j < 4 * n; ++j) {
            if (face[j] < 0)
                continue;
            ++b;
            int t = j;
            do {
                int next = face[t];
                face[t] = -1;
                t = next;
            } while (t != j);
        }
        require(b > 0 && b <= n + 2 && (n + 2 - b) % 2 == 0);
        return (n + 2 - b) / 2;
    }
};

struct Total {
    std::uint64_t words = 0, masks = 0, planar_range = 0;
    Count balanced{};
};

void inspect(const Word &w, Total &t) {
    const Graph g(w);
    Count freq{};
    const unsigned all = 1u << g.n;
    for (unsigned mask = 0; mask < all; ++mask)
        ++freq[g.genus(mask)];
    ++t.words;
    t.masks += all;
    if (freq[0] > 0 && freq[0] < all)
        require(freq[0] <= all / 4);
    if (freq[0] && freq[1] && freq[0] + freq[1] == all)
        ++t.planar_range;
    for (int m = 0; m < g.n; ++m)
        if (freq[m] == all / 2 && freq[m + 1] == all / 2) {
            require(m >= 1 && g.n >= 2 * m + 1);
            ++t.balanced[m];
        }
}

// Match the first free position to every possible mate. Retain rotations and
// reflections of the position set. Label names are fixed by first appearance.
void pairings(Word &w, int x, Total &t) {
    auto first = std::find(w.begin(), w.end(), -1);
    if (first == w.end()) {
        inspect(w, t);
        return;
    }
    *first = x;
    for (auto j = first + 1; j != w.end(); ++j)
        if (*j < 0) {
            *j = x;
            pairings(w, x + 1, t);
            *j = -1;
        }
    *first = -1;
}

Word chain(int m, int n) {
    // a=0, c_i=2i-1, p_i=2i. All extra labels are fresh adjacent pairs.
    require(m >= 1 && n >= 2 * m + 1);
    Word w{0, 1, 0};
    for (int i = 1; i < m; ++i)
        w.insert(w.end(), {2 * i + 1, 2 * i, 2 * i - 1, 2 * i});
    w.insert(w.end(), {2 * m, 2 * m - 1, 2 * m});
    for (int i = 2 * m + 1; i < n; ++i)
        w.insert(w.end(), {i, i});
    return w;
}

std::uint64_t check_chain(int m, int n) {
    Graph g(chain(m, n));
    const unsigned c = 1u << (2 * m - 1), p = 1u << (2 * m);
    std::uint64_t count = 0;
    for (unsigned mask = 0; mask < (1u << n); ++mask)
        if (!(mask & c)) {
            int a = g.genus(mask), b = g.genus(mask ^ c ^ p);
            require(std::min(a, b) == m && std::max(a, b) == m + 1);
            count += 2;
        }
    require(count == (1u << n));
    return count;
}
} // namespace

int main() {
    std::cout << "n matchings masks range_0_1 balanced_by_positive_minimum\n";
    std::uint64_t expected = 1;
    for (int n = 1; n <= 7; ++n) {
        Word w(2 * n, -1);
        Total t;
        pairings(w, 0, t);
        expected *= 2 * n - 1;
        require(t.words == expected && t.masks == expected * (1u << n));
        require((t.planar_range > 0) == (n >= 3));
        std::cout << n << " " << t.words << " " << t.masks << " " << t.planar_range;
        for (int m = 1; m <= 3; ++m) {
            require((t.balanced[m] > 0) == (n >= 2 * m + 1));
            std::cout << " " << t.balanced[m];
        }
        std::cout << "\n";
    }
    std::uint64_t checked = 0;
    int cases = 0;
    for (int m = 1; m <= 10; ++m)
        for (int n = 2 * m + 1; n <= std::min(2 * m + 4, limit); ++n) {
            checked += check_chain(m, n);
            ++cases;
        }
    std::cout << "Chain and padding: " << cases << " words, " << checked << " masks, "
              << checked / 2 << " pairs verified.\n";
}
