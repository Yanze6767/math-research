// Interval dynamic programming for Arredondo's nesting index and Question 1.
// The manuscript uses the same names F (forest), H (return interior) and
// A (repeat chain). Intervals are half-open. Endpoints are numbered from 0.
#pragma once

#include <algorithm>
#include <cstddef>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace insertion {

template <class T> class Table {
    std::size_t stride_;
    std::vector<T> data_;

  public:
    explicit Table(int positions)
        : stride_(static_cast<std::size_t>(positions) + 1), data_(stride_ * stride_, T{}) {}
    T &operator()(int i, int j) { return data_[stride_ * i + j]; }
    T operator()(int i, int j) const { return data_[stride_ * i + j]; }
};

using Scores = Table<int>;
using Marks = Table<unsigned char>;

struct Layer {
    Scores F, H, A;
    explicit Layer(int m) : F(m), H(m), A(m) {}
};

struct Active {
    Marks F, H, A;
    explicit Active(int m) : F(m), H(m), A(m) {}
};

struct Profile {
    int index;
    Marks covered;
    // The inserted letter is fresh. A covered pair preserves the index.
    int after(int p, int q) const { return index + (covered(p, q) ? 0 : 1); }
};

class Word {
    int m;
    std::vector<int> r; // mate of every position

    // Return the best score of a repeat spanning [i,b), or zero if no
    // repeat has those outer positions. A first = last chain is legal.
    int repeat(const Layer &t, const Scores &low, int i, int b) const {
        int j = r[b - 1];
        if (t.A(i, j) == 0)
            return 0;
        return t.A(i, j) + low(j + 1, r[i]);
    }

    int append(const Layer &t, const Scores &low, int i, int k, int j) const {
        return t.A(i, k) + low(k + 1, j) + low(r[k] + 1, r[j]) + 1;
    }

    int nest(const Layer &t, const Scores &low, int a, int i, int b) const {
        return low(a, i) + 1 + t.H(i + 1, r[i]) + low(r[i] + 1, b);
    }

    Layer advance(const Scores &low) const {
        Layer t(m);
        for (int i = 0; i < m; ++i)
            if (i < r[i]) {
                t.A(i, i) = 1;
                for (int j = i + 1; j < r[i]; ++j)
                    if (r[i] < r[j]) {
                        for (int k = i; k < j; ++k)
                            if (t.A(i, k) && r[k] < r[j])
                                t.A(i, j) = std::max(t.A(i, j), append(t, low, i, k, j));
                    }
            }
        for (int len = 1; len <= m; ++len)
            for (int a = 0; a + len <= m; ++a) {
                int b = a + len;
                int h = low(a, b);
                for (int i = a; i < b; ++i)
                    if (i < r[i] && r[i] < b)
                        h = std::max(h, nest(t, low, a, i, b));
                t.H(a, b) = h;

                int f = std::max(h, repeat(t, low, a, b));
                for (int c = a + 1; c < b; ++c)
                    f = std::max(f, t.F(a, c) + t.F(c, b));
                t.F(a, b) = f;
            }
        return t;
    }

    // Follow every maximizing production. This is a reverse pass over a
    // DAG of optimal parses. Empty boundary factors
    // mark possible sites of a new last-round block of one letter.
    void forests(const Layer &t, const Scores &low, Active &on, Marks &prev) const {
        for (int len = m; len >= 0; --len)
            for (int a = 0; a + len <= m; ++a) {
                int b = a + len;
                if (!on.F(a, b))
                    continue;
                int f = t.F(a, b);
                if (f == t.H(a, b))
                    on.H(a, b) = 1;
                if (!len)
                    continue;
                on.F(a, a) = on.F(b, b) = 1;
                for (int c = a + 1; c < b; ++c)
                    if (f == t.F(a, c) + t.F(c, b))
                        on.F(a, c) = on.F(c, b) = 1;
                int j = r[b - 1];
                if (t.A(a, j) && f == repeat(t, low, a, b)) {
                    on.A(a, j) = 1;
                    prev(j + 1, r[a]) = 1;
                }
            }
    }

    void returns(const Layer &t, const Scores &low, Active &on, Marks &prev,
                 Marks &covered) const {
        for (int len = m; len >= 0; --len)
            for (int a = 0; a + len <= m; ++a) {
                int b = a + len;
                if (!on.H(a, b))
                    continue;
                int h = t.H(a, b);
                if (h == low(a, b))
                    prev(a, b) = 1;
                for (int i = a; i < b; ++i)
                    if (i < r[i] && r[i] < b && h == nest(t, low, a, i, b)) {
                        prev(a, i) = on.H(i + 1, r[i]) = prev(r[i] + 1, b) = 1;
                    }
                // A new pair in a return chain, possibly at its center.
                for (int p = a; p <= b; ++p)
                    for (int q = p; q <= b; ++q)
                        if (h == low(a, p) + t.H(p, q) + low(q, b))
                            covered(p, q) = 1;
            }
    }

    void repeats(const Layer &t, const Scores &low, Active &on, Marks &prev,
                 Marks &covered) const {
        Marks edge(m);
        for (int i = 0; i < m; ++i)
            for (int j = m - 1; j > i; --j)
                if (on.A(i, j)) {
                    for (int k = i; k < j; ++k)
                        if (t.A(i, k) && r[k] < r[j] && t.A(i, j) == append(t, low, i, k, j)) {
                            on.A(i, k) = edge(k, j) = 1;
                            prev(k + 1, j) = prev(r[k] + 1, r[j]) = 1;
                        }
                }
        for (int i = 0; i < m; ++i)
            for (int j = i; j < m; ++j)
                if (t.A(i, j)) {
                    if (edge(i, j)) {
                        // Slot between consecutive members of a repeat chain.
                        for (int p = i + 1; p <= j; ++p)
                            if (low(i + 1, j) == low(i + 1, p) + low(p, j))
                                for (int q = r[i] + 1; q <= r[j]; ++q)
                                    if (low(r[i] + 1, r[j]) == low(r[i] + 1, q) + low(q, r[j]))
                                        covered(p, q) = 1;
                    }
                    for (int c = j + 1; c <= r[i]; ++c) {
                        int middle = t.A(i, j) + low(j + 1, c) + low(c, r[i]);
                        // The new letter is first, respectively last, in each half.
                        for (int p = 0; p <= i; ++p)
                            if (on.F(p, r[j] + 1) && t.F(p, r[j] + 1) == low(p, i) + middle)
                                covered(p, c) = 1;
                        for (int q = r[j] + 1; q <= m; ++q)
                            if (on.F(i, q) && t.F(i, q) == middle + low(r[j] + 1, q))
                                covered(c, q) = 1;
                    }
                }
    }

  public:
    // A matching is a fixed-point-free involution of the positions.
    explicit Word(std::vector<int> mate) : m(0), r(std::move(mate)) {
        if (r.size() >= static_cast<std::size_t>(std::numeric_limits<int>::max()))
            throw std::invalid_argument("Too many positions");
        m = static_cast<int>(r.size());
        for (int i = 0; i < m; ++i)
            if (r[i] < 0 || r[i] >= m || r[i] == i || r[r[i]] != i)
                throw std::invalid_argument("Invalid pairing of positions");
    }

    // Two adjacent layers suffice when only the index is requested.
    int index() const {
        Scores low(m);
        int saving = 0;
        for (int h = 1; h <= m / 2; ++h) {
            low = advance(low).F;
            saving = std::max(saving, low(0, m) - h);
            if (low(0, m) == m / 2)
                break;
        }
        return m / 2 - saving;
    }

    Profile analyse() const {
        std::vector<Layer> table;
        table.emplace_back(m);
        int saving = 0;
        for (int h = 1; h <= m / 2; ++h) {
            table.push_back(advance(table.back().F));
            int kept = table.back().F(0, m);
            saving = std::max(saving, kept - h);
            if (kept == m / 2)
                break;
        }
        Profile out{m / 2 - saving, Marks(m)};
        Active on(m);
        for (int h = static_cast<int>(table.size()) - 1; h > 0; --h) {
            const Layer &t = table[h];
            const Scores &low = table[h - 1].F;
            Active prev(m);
            if (t.F(0, m) - h == saving)
                on.F(0, m) = 1;
            forests(t, low, on, prev.F);
            returns(t, low, on, prev.F, out.covered);
            repeats(t, low, on, prev.F, out.covered);
            on = std::move(prev);
        }
        return out;
    }
};

} // namespace insertion
