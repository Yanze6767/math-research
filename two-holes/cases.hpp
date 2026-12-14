#pragma once
#include "model.hpp"

// Five fixed bands and four open intervals of length growing with H.
// Every residue used at this level is modulo 24.
using Vec = vector<Val>;
vector<Val> atoms(int e, bool positions) {
    vector<Val> out;
    auto all = [&](int a, int b, int c, int d) {
        for (int r = 0; r < 24; r++) {
            out.push_back({a, b, c, d, r, 24});
        }
    };
    if (positions) {
        int z[] = {0, 0, e, 2 * e, 2 * e};
        for (int i = 0; i <= 4; i++) {
            int a = i == 0 ? 0 : -8, b = i == 4 ? 0 : 8;
            for (int t = a; t < b; t++) {
                out.push_back(Val::fixedAt(i, t + z[i]));
            }
            if (i < 4) {
                all(i, 8 + z[i], i + 1, z[i + 1] - 1 - 8);
            }
        }
    } else {
        for (int t = 1; t < 13; t++) {
            out.push_back(Val::fixedAt(0, t));
        }
        all(0, 13, 2, e - 5);
        for (int t = 5 - 1; t >= 0; t--) {
            out.push_back(Val::fixedAt(2, e - t));
        }
    }
    return out;
}

// Unlike the later divisions, these intervals are disjoint. The verifier
// also checks that this ordering admits every possible pair p<q up to reversal.
struct Grid {
    Vec ps, ms;
    vector<int> mirror;
    int H, e, N;
    Grid(int group) : H(50 + group / 2), e(group % 2) {
        require(0 <= group && group < 48, "class index");
        ps = atoms(e, true);
        ms = atoms(e, false);
        N = int(ps.size());
        require(N == 160 && ms.size() == 41, "grid size");
        for (int i = 0; i < N; i++) {
            Val w = ps[i].mirror(4, 2 * e - 1, H);
            int k = 0;
            while (k < N && (w < ps[k] || ps[k] < w)) {
                k++;
            }
            require(k < N, "missing mirror");
            mirror.push_back(k);
        }
        for (int i = 0; i < N; i++) {
            require(mirror[mirror[i]] == i, "mirror is not involutive");
            for (int j = 0; j < N; j++) {
                if (ps[i].a >= ps[j].c && ps[i].pick(H) >= ps[j].last(H)) {
                    continue;
                }
                require(valid(i, j) || valid(mirror[j], mirror[i]), "omitted pair");
            }
        }
    }
    Case root(int i, int j, Val m) const { return {H, 24, e, ps[i], ps[j], m}; }
    bool valid(int i, int j) const {
        if (i > j && !(ps[i].a == ps[j].a && ps[i].q && ps[j].q)) {
            return false;
        }
        if (i == j && !ps[i].q) {
            return false;
        }
        return pair{i, j} <= pair{mirror[j], mirror[i]};
    }
    bool needed(int i, int j, Val m) const { return valid(i, j) && root(i, j, m).parity(); }
};
Vec refine(Val v, int H, int low, int high) {
    // Split off the first or last matching offset when it is near an end.
    // Both offsets are constant along the entire progression of H.
    if (!v.q) {
        return {v};
    }
    Vec a;
    int x = v.pick(H) - v.a * H, y = v.last(H) - v.c * H;
    if (x < low) {
        a.push_back(Val::fixedAt(v.a, x));
        v.b = x + 1;
    }
    if (y > high) {
        a.push_back(Val::fixedAt(v.c, y));
        v.d = y - 1;
    }
    a.push_back(v);
    return a;
}
Vec positions(Val v, const Case& c, int margin) {
    int z[] = {0, 0, c.e, 2 * c.e, 2 * c.e};
    if (v.fixed()) {
        return {v};
    }
    return refine(v, c.h0, z[v.a] + margin, z[v.c] - 1 - margin);
}
Vec labels(Val v, const Case& c, int minB, int top, int radius = 0) {
    if (v.fixed()) {
        return {v};
    }
    auto A = refine(v, c.h0, minB, c.e - top);
    Vec R;
    for (auto w : A) {
        if (w.fixed() || !radius) {
            R.push_back(w);
            continue;
        }
        require(w.a == 0 && w.c == 2, "interior split");
        R.push_back({0, w.b, 1, -radius - 1, w.s, w.q});
        R.push_back({1, radius + 1, 2, w.d, w.s, w.q});
        for (int t = -radius; t <= radius; t++) {
            if (mod(c.h0 + t - w.s, w.q) == 0) {
                R.push_back(Val::fixedAt(1, t));
            }
        }
    }
    return R;
}
Vec twice(Val v, int newQ) {
    if (!v.q || v.q >= newQ) {
        return {v};
    }
    require(newQ % v.q == 0, "residue refinement");
    Vec out;
    for (int r = v.s; r < newQ; r += v.q) {
        Val y = v;
        y.s = r;
        y.q = newQ;
        out.push_back(y);
    }
    return out;
}
bool pair_room(const Case& u) {
    return u.p.a < u.q.c || u.p.pick(u.h0) < u.q.last(u.h0);
}
// Strengthen interval bounds using the congruences and p<q. The inequalities
// at the first H are valid forever since the slopes are integral and every residue divides Q.
static void trim(Case& u) {
    auto& x = u.p;
    auto& y = u.q;
    int h = u.h0;
    int g = gcd(x.q, y.q);
    int inc = 1;
    if (g) {
        inc = 1 + mod(y.pick(h) - x.pick(h) - 1, g);
    }
    if (x.q && x.c == y.c) {
        x.d = min(x.d, y.last(h) - y.c * h - inc);
    }
    if (y.q && y.a == x.a) {
        y.b = max(y.b, x.pick(h) - x.a * h + inc);
    }
    if (x.q) {
        x.b = x.pick(h) - x.a * h;
        x.d = x.last(h) - x.c * h;
    }
    if (y.q) {
        y.b = y.pick(h) - y.a * h;
        y.d = y.last(h) - y.c * h;
    }
}

bool empty_at(Case u, int H) {
    for (auto w : {u.p, u.q, u.m}) {
        if (w.pick(H) > w.last(H)) {
            return true;
        }
    }
    return u.p.pick(H) >= u.q.last(H);
}
void tighten(Case& u) {
    trim(u);
    for (int i = 0; i < 5 && empty_at(u, u.h0); i++) {
        u.h0 += u.Q;
    }
}
vector<Case> cells(Case u, int Q, int P, int M, int R, int B, int top, int radius) {
    vector<Case> out;
    for (int i = u.h0; i < u.h0 + Q; i += u.Q) {
        auto c = u;
        c.h0 = i;
        c.Q = Q;
        auto A = positions(c.p, c, R), D = positions(c.q, c, R);
        auto T = labels(c.m, c, B, top, radius);
        for (auto x : A) {
            for (auto y : D) {
                for (auto t : T) {
                    for (auto p : twice(x, P)) {
                        for (auto q : twice(y, P)) {
                            for (auto m : twice(t, M)) {
                                Case v{i, Q, c.e, p, q, m};
                                if (pair_room(v)) {
                                    tighten(v);
                                    out.push_back(v);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return out;
}
vector<Case> refine_more(Case u, int prec, int pos, int mres, int radius, int minB, int top) {
    vector<Case> R;
    for (int h = u.h0; h < u.h0 + prec; h += u.Q) {
        auto middle = twice(u.m, mres);
        Vec A = twice(u.p, pos), D = twice(u.q, pos);
        for (auto x : A) {
            for (auto y : D) {
                for (auto m : middle) {
                    Case t{h, prec, u.e, x, y, m};
                    if (!pair_room(t)) {
                        continue;
                    }
                    trim(t);
                    Vec L;
                    if (m.q) {
                        L = refine(m, h, m.a == 0 ? minB : m.b, m.c == 2 ? t.e - top : m.d);
                    } else {
                        L.push_back(m);
                    }
                    for (auto p : positions(t.p, t, radius)) {
                        for (auto q : positions(t.q, t, radius)) {
                            for (auto l : L) {
                                Case w{h, prec, u.e, p, q, l};
                                if (!pair_room(w)) {
                                    continue;
                                }
                                tighten(w);
                                R.push_back(w);
                            }
                        }
                    }
                }
            }
        }
    }
    return R;
}

// A non-leaf at depth t has exactly these children in this order.
// Some children can cover a superset of the inputs left by their parent.
vector<Case> children(const Case& u, int depth) {
    switch (depth) {
    case 0:
        return cells(u, 24, 24, 24, 16, 25, 6, 0);
    case 1:
        return cells(u, 48, 24, 48, 17, 26, 6, 19);
    case 2:
        return refine_more(u, 48, 48, 48, 18, 26, 7);
    case 3:
        return refine_more(u, 96, 48, 48, 26, 50, 9);
    case 4:
        return refine_more(u, 96, 96, 96, 30, 50, 9);
    default:
        throw logic_error("unresolved at maximum depth");
    }
}
