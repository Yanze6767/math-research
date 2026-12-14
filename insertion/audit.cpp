// The small-word oracle implements Arredondo's Definitions 3.6--3.9 directly.
// It has no interval recursion, relaxed rounds, or optimal parse marks.
#include "analysis.hpp"
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>

namespace {
using Key = std::uint64_t;
using Letter = unsigned;
using Word = std::vector<int>;

void require(bool b, const std::string &msg) {
    if (!b)
        throw std::runtime_error(msg);
}

struct Oracle {
    std::array<std::unordered_map<Key, int>, 9> data;

    // Canonicalize by order of first occurrence, optionally discarding
    // specified labels. All keys are stored in tables indexed by size.
    static Key key(const Word &w, unsigned removed = 0) {
        unsigned label[8] = {};
        unsigned next = 1;
        Key k = 0;
        for (Letter a : w)
            if (!(removed & (1u << a))) {
                if (!label[a])
                    label[a] = next++;
                k = (k << 4) | label[a];
            }
        return k;
    }

    int value(const Word &w) const { return data[w.size() / 2].at(key(w)); }

    int erase(const Word &w, unsigned removed) const {
        int n = static_cast<int>(w.size() / 2);
        for (unsigned b = removed; b; b &= b - 1)
            --n;
        return data[n].at(key(w, removed));
    }

    int evaluate(const Word &w) const {
        const int m = static_cast<int>(w.size());
        int best = m / 2;
        for (int i = 0; i < m / 2; ++i)
            best = std::min(best, 1 + erase(w, 1u << i));
        // The union of all blocks equals that of all maximal blocks. Test
        // both forms on literal substrings before performing any deletion.
        unsigned removed = 0;
        for (int i = 0; i < m; ++i)
            for (int h = 1; i + 2 * h <= m; ++h) {
                bool same = true, reversed = true;
                for (int j = 0; j < h; ++j) {
                    same &= w[i + j] == w[i + h + j];
                    reversed &= w[i + j] == w[i + 2 * h - 1 - j];
                }
                if (same || reversed)
                    for (int j = 0; j < h; ++j)
                        removed |= 1u << w[i + j];
            }
        if (removed)
            best = std::min(best, 1 + erase(w, removed));
        return best;
    }
};

template <class Visitor> void enumerate(Word &w, int a, const Visitor &visit) {
    auto p = std::find(w.begin(), w.end(), -1);
    if (p == w.end()) {
        visit(w);
        return;
    }
    *p = a;
    for (auto q = p + 1; q != w.end(); ++q)
        if (*q == -1) {
            *q = a;
            enumerate(w, a + 1, visit);
            *q = -1;
        }
    *p = -1;
}

std::vector<int> matching(const Word &w) {
    std::vector<int> mate(w.size(), -1), first(w.size() / 2, -1);
    for (int i = 0; i < static_cast<int>(w.size()); ++i) {
        int &f = first.at(w[i]);
        if (f == -1)
            f = i;
        else {
            mate[i] = f;
            mate[f] = i;
        }
    }
    return mate;
}

std::string show(const Word &w) {
    std::string s;
    for (int x : w)
        s += char('A' + x);
    return s;
}

template <class Exact> long long verify(const Word &w, int expected, const Exact &exact) {
    const int m = static_cast<int>(w.size());
    insertion::Word input(matching(w));
    auto prof = input.analyse();
    if (prof.index != expected || input.index() != expected)
        throw std::runtime_error("Wrong index: " + show(w));
    long long covered = 0;
    Word out;
    out.reserve(m + 2);
    for (int p = 0; p <= m; ++p)
        for (int q = p; q <= m; ++q) {
            out.clear();
            for (int i = 0; i <= m; ++i) {
                if (i == p)
                    out.push_back(m / 2);
                if (i == q)
                    out.push_back(m / 2);
                if (i < m)
                    out.push_back(w[i]);
            }
            int actual = exact(out);
            if (actual != prof.after(p, q)) {
                throw std::runtime_error("Wrong prediction: " + show(w) + " -> " + show(out) +
                                         " at " + std::to_string(p) + "," + std::to_string(q) +
                                         " expected " + std::to_string(actual) + " got " +
                                         std::to_string(prof.after(p, q)));
            }
            covered += prof.covered(p, q);
        }
    return covered;
}

long long pairs(int n) { return (2 * n + 1LL) * (n + 1); }

void small(int through) {
    require(0 <= through && through <= 7, "Base size must be between 0 and 7");
    Oracle oracle;
    long long total = 0, checked = 0;
    std::cout << "n   words   insertion pairs   preserving   stable words   index histogram\n";
    for (int n = 0; n <= through + 1; ++n) {
        Word w(2 * n, -1);
        auto &row = oracle.data[n];
        std::size_t count = n ? oracle.data[n - 1].size() * (2 * n - 1) : 1;
        row.reserve(count);
        enumerate(w, 0, [&](const Word &s) { row.emplace(Oracle::key(s), oracle.evaluate(s)); });
        require(row.size() == count, "Missing pairings");
        if (!n)
            continue;
        int k = n - 1;
        long long stable = 0, covered = 0;
        std::vector<int> hist(k + 1);
        Word base(2 * k, -1);
        enumerate(base, 0, [&](const Word &s) {
            int index = oracle.value(s);
            ++hist.at(index);
            long long c = verify(s, index, [&](const Word &ext) { return oracle.value(ext); });
            covered += c;
            stable += (c == pairs(k));
        });
        auto words = oracle.data[k].size();
        total += words;
        checked += words * pairs(k);
        std::cout << k << "   " << words << "   " << words * pairs(k) << "   " << covered << "   "
                  << stable << "   ";
        for (int j = (k ? 1 : 0); j <= k; ++j)
            std::cout << (j == (k ? 1 : 0) ? "" : ",") << hist[j];
        std::cout << std::endl;
    }
    std::cout << "Direct recurrence: " << total << " base words, " << checked << " insertions.\n";
}

void examples() {
    std::string s;
    int expected;
    int count = 0;
    while (std::cin >> s >> expected) {
        ++count;
        Word w;
        for (char c : s)
            w.push_back(c - 'A');
        long long covered = verify(
            w, expected, [](const Word &ext) { return insertion::Word(matching(ext)).index(); });
        require(covered == pairs(static_cast<int>(w.size() / 2)), "An example was not stable");
        std::cout << "Recomputed " << covered << " extensions of " << s << ", all with index "
                  << expected << ".\n";
    }
    require(count == 3, "Expected three examples");
}
} // namespace

int main(int argc, char **argv) {
    try {
        small(argc > 1 ? std::stoi(argv[1]) : 7);
        examples();
    } catch (const std::exception &e) {
        std::cerr << "Error: " << e.what() << "\n";
        return 1;
    }
}
