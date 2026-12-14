#pragma once
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <cstdlib>
#include <cmath>
#include <stdexcept>
#include <memory>
#include <tuple>
#include <utility>
#include <cstdint>
#include <string>
#include <cassert>
#include <vector>
using namespace std;

// The verifier uses bounded coefficients, independent of the requested order.
// Terminate on incomplete coverage even in builds with assertions disabled.
void require(bool cond, const char* why) {
    if (!cond) {
        throw logic_error(why);
    }
}
int mod(int a, int b) {
    int c = a % b;
    return c < 0 ? c + b : c;
}
int ceilTo(int a, int s, int b) {
    return a + mod(s - a, b);
}
int floorTo(int a, int s, int b) {
    return a - mod(a - s, b);
}
struct Val {
    // Inclusive affine bounds with slopes a,c. If q>0 the coordinate must be s modulo q.
    int a, b, c, d, s, q; // q=0 if fixed
    int lo(int H) const { return a * H + b; }
    int hi(int H) const { return c * H + d; }
    int value(int H) const {
        assert(!q);
        return lo(H);
    }
    int pick(int H) const { return q ? ceilTo(lo(H), s, q) : value(H); }
    int last(int H) const { return q ? floorTo(hi(H), s, q) : value(H); }
    bool fixed() const { return q == 0; }
    int rem(int H, int D) const {
        assert(!q || q % D == 0);
        return mod(q ? s : value(H), D);
    }
    bool contains(int y, int H) const {
        return lo(H) <= y && y <= hi(H) && (!q || mod(y - s, q) == 0);
    }
    bool ge(int u, int v, int H) const { return a >= u && pick(H) >= u * H + v; }
    bool le(int u, int v, int H) const { return c <= u && last(H) <= u * H + v; }
    Val reflect(int slope, int off) const {
        // mirror at slope*H + off
        return {slope - c, off - d, slope - a, off - b, q ? mod(off - s, q) : 0, q};
    }
    Val mirror(int slope, int off, int H) const {
        Val v = reflect(slope, off);
        if (q) {
            v.s = mod(v.s + slope * H, q);
        }
        return v;
    }
    static Val fixedAt(int a, int b) { return {a, b, a, b, 0, 0}; }
    bool operator<(const Val& v) const {
        return tie(a, b, c, d, q, s) < tie(v.a, v.b, v.c, v.d, v.q, v.s);
    }
};
ostream& operator<<(ostream& o, const Val& v) {
    auto aff = [&](int a, int b) {
        if (a) {
            o << a << "H";
            if (b >= 0) {
                o << "+";
            }
        }
        o << b;
    };
    aff(v.a, v.b);
    if (v.q) {
        o << ":";
        aff(v.c, v.d);
        o << "%" << v.q << "=" << v.s;
    }
    return o;
}
struct Case {
    int h0, Q, e;
    Val p, q, m;
    int n(int H) const { return 2 * H + e; }
    // Encoding scale for pairs of coefficients. No extrapolation from a numerical sample.
    int base() const { return h0 + Q * 50; }
    bool parity() const { return (p.rem(h0, 2) + q.rem(h0, 2) + m.rem(h0, 2) + h0) % 2 == 0; }
};
ostream& operator<<(ostream& o, const Case& c) {
    return o << c.h0 << "+" << c.Q << "i " << c.e << " " << c.p << " " << c.q << " " << c.m;
}
struct Form {
    int k, rev, a, c, B;
};
ostream& operator<<(ostream& o, const Form& f) {
    return o << "k" << f.k << "," << f.rev << "," << f.a << "," << f.c << " B" << f.B;
}
struct Move {
    int j, s, z, first; // j strip, s=0 for fixed blank
};
ostream& operator<<(ostream& o, const Move& u) {
    return o << "(" << u.j << "," << u.s << "," << u.z << "," << u.first << ")";
}
struct Plan {
    Form f;
    Move acts[2];
    bool relay;
    // Subscripts m and b denote the missing distance and the bridge.
    // j picks a strip, d a step (zero for no cut), s a sign. For the
    // successive cuts of page 7, ms is twice the first sign.
    int mj = 0, md = 0, ms = 0;
    int bj = 0, bd = 0, bs = 0, K = 0;
    int x = 0, y = 0; // encoded endpoints of the bridge
};
ostream& operator<<(ostream& o, const Plan& u) {
    return o << u.f << " S" << u.acts[0] << u.acts[1] << " relay" << u.relay << " m(" << u.mj << ","
             << u.md << "," << u.ms << ") k(" << u.bj << "," << u.bd << "," << u.bs << ") " << u.K
             << " at " << u.x << "/" << u.y;
}

struct Witness {
    Plan layout;
    vector<pair<int, int>> links; // encoded length and starting site
};
struct Tree {
    shared_ptr<const Witness> leaf;
    vector<Tree> children;
};
