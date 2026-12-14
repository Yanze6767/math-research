#pragma once
#include "model.hpp"
#include <tuple>
// Audit a plan on an entire family independently of the search. For fixed labels
// and free sites all coordinates are affine in H. Variable ranks are used only
// through interval membership and fixed residues, proved below.
namespace audit {
using namespace std;

struct Line {
    int a, b;
    int at(int H) const { return a * H + b; }
    Line operator-(Line t) const { return {a - t.a, b - t.b}; }
    Line operator+(int x) const { return {a, b + x}; }
    bool operator==(Line t) const { return a == t.a && b == t.b; }
};
struct Param {
    Line lo, hi;
    int res, period;
    bool fixed() const { return period == 0; }
    bool anchored() const { return lo == hi && fixed(); }
    bool operator==(Line t) const { return anchored() && lo == t; }
    int bot(int H) const {
        int s = lo.at(H);
        return fixed() ? s : s + ((res - s) % period + period) % period;
    }
    int top(int H) const {
        int s = hi.at(H);
        return fixed() ? s : s - ((s - res) % period + period) % period;
    }
    bool above(Line t, int H) const { return lo.a >= t.a && bot(H) >= t.at(H); }
    bool below(Line t, int H) const { return hi.a <= t.a && top(H) <= t.at(H); }
    bool allows(int x, int H) const {
        return lo.at(H) <= x && x <= hi.at(H) && (fixed() || (x - res) % period == 0);
    }
    bool constant_mod(int m, int Q) const {
        return fixed() ? (lo.a * Q) % m == 0 : period % m == 0;
    }
    int mod_at(int m, int H) const { return ((bot(H) % m) + m) % m; }
    Param shift(int s) const { return {lo + s, hi + s, res + s, period}; }
    Param minus(Line t, int H) const { return {lo - t, hi - t, res - t.at(H), period}; }
    Param from(Line t, int H) const { return {t - hi, t - lo, t.at(H) - res, period}; }
};
Param atom(const Val& x) {
    return {{x.a, x.b}, {x.c, x.d}, x.s, x.q};
}
Param fixed(Line x) {
    return {x, x, 0, 0};
}

struct Bag {
    array<Line, 180> x;
    int n = 0;
    void put(Line a) {
        if (n == 180) {
            throw logic_error("capacity");
        }
        x[n++] = a;
    }
    bool take(Line v) {
        for (int j = 0; j < n; ++j) {
            if (x[j] == v) {
                x[j] = x[--n];
                return true;
            }
        }
        return false;
    }
    bool contains(Line v) const {
        for (int j = 0; j < n; ++j) {
            if (x[j] == v) {
                return true;
            }
        }
        return false;
    }
};
struct Band {
    Line start, end, limit; // number of ranks increases by Q when H increases by Q
    Line site(int s, int t) const { return s == 1 ? start + t : end + (-t); }
    Line diameter() const { return end - start; }
    Param rank(Param x, int s, int H) const { return s == 1 ? x.minus(start, H) : x.from(end, H); }
};
struct Phase {
    int j, d, r;
};
struct Scratch {
    Band strip[2];
    Param hole[2], original[2];
    Phase occupied[4];
    int used = 0;
    Bag free, need;
    bool disjoint(Phase f) {
        for (int i = 0; i < used; i++) {
            auto z = occupied[i];
            if (f.j == z.j && (f.r - z.r) % gcd(f.d, z.d) == 0) {
                return false;
            }
        }
        if (used >= 4) {
            return false;
        }
        occupied[used++] = f;
        return true;
    }
};
bool check(const Case& c, const Plan& w, const vector<pair<int, int>>& links) {
    int H = c.h0, Q = c.Q;
    auto [k, rev, left, right, B] = w.f;
    int gap = 2 * k - 1 - left - right;
    if (H < 50 || H > 1024 || (Q != 24 && Q != 48 && Q != 96) || (c.e != 0 && c.e != 1)) {
        return false;
    }
    if (k < 1 || k > 10 || B > 49 || (rev != 0 && rev != 1) || left < 0 || right < 0 || gap < 0 ||
        B < 2) {
        return false;
    }
    // The domain is intersected with 1 <= m <= n, 0 <= p < q < 2n.
    for (auto t : {c.m, c.p, c.q}) {
        if (t.q < 0 || (t.q ? Q % t.q != 0 : !(t.a == t.c && t.b == t.d))) {
            return false;
        }
    }
    for (auto t : w.acts) {
        if (t.z < 0 || t.z > 24) {
            return false;
        }
    }
    if (w.md < 0 || w.md > 48 || w.bd < 0 || w.bd > 48 || abs(w.K) > 100) {
        return false;
    }
    Scratch s;
    s.hole[0] = atom(c.p);
    s.hole[1] = atom(c.q);
    Line last{4, 2 * c.e - 1};
    Line D{2, c.e - k - rev}, E{2, c.e - k - 1 + rev};
    s.strip[0] = {{0, left}, D + left, {}};
    s.strip[1] = {last - E + (-right), last + (-right), {}};
    for (int i = 0; i < left; i++) {
        s.free.put({0, i});
    }
    for (int i = 1; i <= gap; i++) {
        s.free.put(s.strip[0].end + i);
    }
    for (int i = 0; i < right; i++) {
        s.free.put(last + (-i));
    }
    for (int r = 1; r < B; r++) {
        s.need.put({0, r});
    }
    for (int r = 0; r < k; r++) {
        s.need.put({2, c.e - r});
    }
    for (int j = 0; j < 2; j++) {
        auto& z = s.strip[j];
        int D0 = z.diameter().at(H);
        if (D0 < B) {
            return false;
        }
        int L = (D0 - B) / 2 + 1;
        z.limit = {1, L - H};
        int width = D0 + 1 - 2 * L;
        if (width <= 0) {
            return false;
        }
        for (int r = 0; r < width; r++) {
            s.free.put({z.start.a + 1, z.start.b + L - H + r});
        }
    }
    // A swing removes its entire congruence class. The omitted prefix
    // stays free. The last two sites on the opposite arm enter the core.
    for (int i = 0; i < 2; i++) {
        auto [j, side, d, f] = w.acts[i];
        if (!side) {
            continue;
        }
        if ((side != 1 && side != -1) || j < 0 || j > 1 || d < 1 || Q % d || f < -d || f >= 2 * d) {
            return false;
        }
        auto& z = s.strip[j];
        Param t = z.rank(s.hole[i], side, H);
        s.original[i] = t;
        Param e = t.shift(w.relay ? (i ? 2 : -2) * side : 0);
        if (!e.above({0, max(0, f)}, H) || !e.below(z.limit + (-1), H)) {
            return false;
        }
        if (!e.constant_mod(2 * d, Q) || (e.bot(H) - f) % (2 * d)) {
            return false;
        }
        int L = z.limit.at(H);
        int count = (L - 1 - f) / d;
        if (f >= L || count < 0) {
            return false;
        }
        if (count <= 4 && (4 - count) % (Q / d) == 0 &&
            e.allows(f + 2 * d, H + (4 - count) / (Q / d) * Q)) {
            return false;
        }
        if (!s.disjoint({j, d, f})) {
            return false;
        }
        for (int r = f; r >= 0; r -= d) {
            s.need.put(z.diameter() + (-2 * r));
            s.free.put(z.site(1, r));
            s.free.put(z.site(-1, r));
        }
        if (!s.need.take({0, d})) {
            return false;
        }
    }
    for (auto a : w.acts) {
        if (a.s) {
            const auto& z = s.strip[a.j];
            if (!s.free.take(z.site(a.s, a.first))) {
                return false;
            }
            int L = z.limit.at(H);
            int r = a.first + (((L - 1 - a.first) / a.z) + 1) * a.z;
            for (int i : {r, r + a.z}) {
                if (i < L || i > z.diameter().at(H) - L) {
                    return false;
                }
                Line t{z.start.a + 1, z.site(-a.s, i).at(H) - (z.start.a + 1) * H};
                if (!s.free.take(t)) {
                    return false;
                }
            }
        }
    }

    // Classify missing and bridge lengths. Each cut must lie in its band.
    Param m = atom(c.m), b = fixed({1, w.K});
    auto band = [&](int j, Param t) {
        if (j < 0 || j > 1) {
            return false;
        }
        auto d = s.strip[j].diameter();
        return t.above({0, B}, H) && t.below(d, H) && t.constant_mod(2, Q) &&
               (d.at(H) - t.bot(H)) % 2 == 0;
    };
    if (w.md) {
        if (!band(w.mj, m)) {
            return false;
        }
    } else if (!m.anchored() || !s.need.take(m.lo)) {
        return false;
    }
    if (w.bd) {
        if (!band(w.bj, b)) {
            return false;
        }
        if (!(m.below(b.lo + (-1), H) || m.above(b.lo + 1, H) ||
              (!m.fixed() && (m.res - b.bot(H)) % m.period != 0))) {
            return false;
        }
    }
    auto replace = [&](int j, Param t, int d, int side, int shift) {
        if (!band(j, t) || d <= 0 || Q % d || !t.constant_mod(2 * d, Q) ||
            (side != 1 && side != -1)) {
            return false;
        }
        if (!s.need.take({0, d})) {
            return false;
        }
        auto& a = s.strip[j];
        int L = a.limit.at(H);
        int rank = (a.diameter().at(H) - t.bot(H)) / 2;
        if (!s.disjoint({j, d, rank})) {
            return false;
        }
        int r = L + ((rank - L) % d + d) % d;
        if (r < L || r > a.diameter().at(H) - L || r - d < 0) {
            return false;
        }
        auto slot = [&](int sign, int i) {
            int A = a.start.a + 1;
            return Line{A, a.site(sign, i).at(H) - A * H + shift};
        };
        if (!s.free.take(slot(side, r))) {
            return false;
        }
        s.free.put(slot(-side, r - d));
        return true;
    };
    if (abs(w.ms) == 2) {
        if (!w.bd || w.md != 1 || w.bj != w.mj || w.bd < 2 || !s.need.take({0, 1})) {
            return false;
        }
        for (auto a : w.acts) {
            if (a.s && a.j == w.mj) {
                return false;
            }
        }
        int j = w.mj, shift = w.ms / 2;
        auto& z = s.strip[j];
        int left = z.start.a + 1;
        Line l{left, z.start.b + z.limit.b}, r{left, z.end.b - z.limit.b};
        if (!s.free.take(shift == 1 ? l : r)) {
            return false;
        }
        s.free.put((shift == 1 ? r : l) + shift);
        // The second (inner) cut is the smaller length. If their order can
        // change, require the same residue for both possible inner ranks.
        bool msmall = m.below(b.lo + (-1), H), bsmall = m.above(b.lo + 1, H);
        if (!msmall && !bsmall &&
            (!m.constant_mod(2 * w.bd, Q) || (m.bot(H) - b.bot(H)) % (2 * w.bd))) {
            return false;
        }
        if (!replace(j, msmall ? m : b, w.bd, w.bs, shift)) {
            return false;
        }
    } else {
        if (w.md && !replace(w.mj, m, w.md, w.ms, 0)) {
            return false;
        }
        if (w.bd && !replace(w.bj, b, w.bd, w.bs, 0)) {
            return false;
        }
    }
    if (w.relay) {
        auto a = w.acts[0], b1 = w.acts[1];
        if (!a.s || a.j != b1.j || a.s != b1.s) {
            return false;
        }
        auto p = s.original[0], q = s.original[1];
        if (!p.constant_mod(4, Q) || !q.constant_mod(4, Q) || (p.bot(H) - q.bot(H)) % 4) {
            return false;
        }
        for (int i = 0; i < s.used; i++) {
            auto t = s.occupied[i];
            if (t.j != a.j) {
                continue;
            }
            if (t.d % 2 || (t.r - p.bot(H)) % 2) {
                return false;
            }
            for (auto x : {p, q}) {
                if (!x.constant_mod(t.d, Q) || (t.r - x.bot(H)) % t.d == 0) {
                    return false;
                }
            }
        }
    }
    for (int i = 0; i < 2; i++) {
        if (!w.acts[i].s) {
            auto h = s.hole[i];
            if (!h.anchored() || !s.free.take(h.lo)) {
                return false;
            }
        }
    }
    // Decode each printed integer as a proposed affine polynomial.
    // Only coefficient-by-coefficient equality in the multisets counts.
    int base = c.base();
    auto symbol = [&](int t) {
        int a = (t + base / 2) / base;
        return Line{a, t - a * base};
    };
    auto join = [&](Line x, Line y) { return s.free.take(x) && s.free.take(y); };
    if (w.bd) {
        Line x = symbol(min(w.x, w.y)), y = symbol(max(w.x, w.y));
        if (!(y - x == b.lo) || !join(x, y)) {
            return false;
        }
    }
    for (auto [d, x] : links) {
        Line t = symbol(d), left = symbol(x), right = symbol(x + d);
        if (!(right - left == t) || !s.need.take(t) || !join(left, right)) {
            return false;
        }
    }
    return !s.free.n && !s.need.n;
}
} // namespace audit
