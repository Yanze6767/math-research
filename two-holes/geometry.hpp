#pragma once
#include "model.hpp"
// Helper functions used by the candidate search and word printer.
template <int N> struct Bag {
    int x[N]{};
    int n = 0;
    int* begin() { return x; }
    int* end() { return x + n; }
    const int* begin() const { return x; }
    const int* end() const { return x + n; }
    bool has(int t) const { return find(begin(), end(), t) != end(); }
    void add(int t) {
        assert(n < N);
        x[n++] = t;
    }
    bool drop(int t) {
        for (int j = 0; j < n; ++j) {
            if (x[j] == t) {
                x[j] = x[--n];
                return true;
            }
        }
        return false;
    }
    void range(int a, int b) {
        for (int j = a; j <= b; j++) {
            add(j);
        }
    }
    void append(const Bag& r) {
        assert(n + r.n <= N);
        copy_n(r.x, r.n, x + n);
        n += r.n;
    }
    int operator[](int i) const { return x[i]; }
};
using Sites = Bag<180>;
template <int N> ostream& operator<<(ostream& o, const Bag<N>& V) {
    o << "[";
    for (int x : V) {
        o << x << " ";
    }
    return o << "]";
}
struct Block {
    int a, D, L;
    int at(int s, int t) const { return a + (s == 1 ? t : D - t); }
    int end() const { return a + D; }
    int cut(int d) const {
        return ((D - d) % 2 == 0 && 0 <= D - d && (D - d) / 2 < L) ? (D - d) / 2 : -1;
    }
};
array<Block, 2> frame(int n, Form f) {
    int D = n - f.k - f.rev, E = 2 * n - 2 * f.k - 1 - D;
    return {{{f.a, D, (D - f.B) / 2 + 1}, {2 * n - 1 - f.c - E, E, (E - f.B) / 2 + 1}}};
}
struct Wing {
    int j, s; // block 0 or 1, left 1 or right -1, s=0 means fixed site
    Val t;    // rank measured from outside
};
Wing locate(Val x, const Case& u, const array<Block, 2>& F) {
    int H = u.h0;
    for (int j = 0; j < 2; j++) {
        auto [a, D, L] = F[j];
        int i = j * 2;
        for (int s : {1, -1}) {
            int k = s == 1 ? i : i + 2;
            int b = (s == 1 ? a : a + D) - k * H;
            auto t = x;
            if (s == 1) {
                t.a -= k;
                t.b -= b;
                t.c -= k;
                t.d -= b;
                if (x.q) {
                    t.s = mod(t.s - a, x.q);
                }
            } else {
                t = x.mirror(k, b, H);
            }
            if (t.ge(0, 0, H) && t.le(1, L - H - 1, H)) {
                return {j, s, t};
            }
        }
    }
    // A fixed site that never enters a wing is allowed.
    if (!x.q) {
        for (int j = 0; j < 2; j++) {
            auto [a, D, L] = F[j];
            int i = 2 * j;
            if (x.le(i, a - i * H - 1, H) || x.ge(i + 2, a + D + 1 - (i + 2) * H, H)) {
                continue;
            }
            if (!x.ge(i + 1, a + L - (i + 1) * H, H) || !x.le(i + 1, a + D - L - (i + 1) * H, H)) {
                return {-1, 0, x};
            }
        }
        return {0, 0, x};
    }
    return {-1, 0, x};
}
struct Counters {
    long long layouts = 0, tries = 0, cover = 0, exact = 0, nodes = 0;
};
ostream& operator<<(ostream& o, const Counters& u) {
    return o << "layouts " << u.layouts << " tries " << u.tries << " cover " << u.cover << " exact "
             << u.exact << " nodes " << u.nodes;
}
