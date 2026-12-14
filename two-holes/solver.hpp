#pragma once
#include "geometry.hpp"
#include "exact.hpp"

struct Solver {
    Case u;
    int H0, H, n0, n; // H is artificial for exact cover, H0 is first order
    Counters& cnt;
    int allowed[60], num = 0;
    int bound = 200, budget = 0, space = 0;
    int preferred = -1;
    Form f;
    array<Block, 2> root, Z;
    Wing P[2];
    Plan plan;
    Sites outer, cores[2], labels;
    int blanks[2], nb = 0;
    int jM = -1, dM = 0, tM = -1;

    vector<pair<int, int>> solution;
    Solver(Case v, Counters& c) : u(v), H0(u.h0), H(u.base()), n0(u.n(H0)), n(u.n(H)), cnt(c) {}
    bool fit(const Form& layout) {
        cnt.layouts++;
        f = layout;
        root = frame(n0, f);
        Z = frame(n, f);
        if (root[0].L < 1 || root[1].L < 1) {
            return false;
        }
        P[0] = locate(u.p, u, root);
        P[1] = locate(u.q, u, root);
        if (P[0].j < 0 || P[1].j < 0) {
            return false;
        }
        // For m use its exact expression if fixed. Other atoms must be entirely in the middle.
        dM = u.m.pick(H);
        tM = -1;
        jM = -1;
        if (!u.m.fixed() && (!u.m.ge(0, f.B, H0) || !u.m.le(2, u.e - f.k, H0))) {
            return false;
        }
        if (f.B <= dM && dM <= n - f.k) {
            jM = (Z[0].D - dM) & 1;
            if (!u.m.le(2, root[jM].D - 2 * H0, H0) || !u.m.ge(0, f.B, H0)) {
                return false;
            }
            tM = Z[jM].cut(dM);
            if (tM < 0) {
                return false;
            }
        }
        plan = {};
        plan.f = layout;
        return true;
    }
    bool shiftable(Val t, int off, int L, int z, int first) {
        // x = t+off; x=first+2bz. b may be zero.
        if (!t.ge(0, max(0, first) - off, H0) || !t.le(1, L - 1 - H0 - off, H0)) {
            return false;
        }
        if (first >= L) {
            return false;
        }
        int M = (L - 1 - first) / z;
        if (M <= 4 && (4 - M) % (u.Q / z) == 0 &&
            t.contains(first + 2 * z - off, H0 + (4 - M) / (u.Q / z) * u.Q)) {
            return false;
        }
        return true;
    }
    bool act(int z0, int z1, int variant = 0) {
        cnt.tries++;
        plan.relay = false;
        int delta[2] = {0, 0};
        if (P[0].s && P[1].s) {
            if (z0 == z1) {
                return false;
            }
            if (P[0].j == P[1].j) {
                int g = gcd(z0, z1);
                if (g == 1) {
                    return false;
                }
                if (P[0].t.rem(H0, g) == P[1].t.rem(H0, g)) {
                    // holes always ordered by physical site in this case
                    if (P[0].s != P[1].s || z0 % 2 || z1 % 2 || 4 % g == 0 || u.Q % 4) {
                        return false;
                    }
                    if (P[0].t.rem(H0, 4) != P[1].t.rem(H0, 4)) {
                        return false;
                    }
                    plan.relay = true;
                    delta[0] = -2 * P[0].s;
                    delta[1] = -delta[0];
                }
            }
        }
        for (int i = 0; i < 2; i++) {
            int z = i ? z1 : z0;
            auto [j, s, t] = P[i];
            plan.acts[i] = {j, s, z, 0};
            if (!s) {
                continue;
            }
            if (!z || z >= f.B || u.Q % z || (t.q && t.q % (2 * z)) || (t.a * u.Q) % (2 * z)) {
                return false;
            }
            int first = mod(t.rem(H0, 2 * z) + delta[i], 2 * z);
            if ((variant >> i) & 1) {
                if (first < z) {
                    return false;
                }
                first -= 2 * z;
            }
            if (!shiftable(t, delta[i], root[j].L, z, first)) {
                return false;
            }
            plan.acts[i].first = first;
            if (plan.relay) {
                for (auto& w : P) {
                    if (w.t.rem(H0, z) == mod(first, z)) {
                        return false;
                    }
                }
            }
        }
        return true;
    }
    // A cut corresponding to the interior m is disjoint from removed top ranks by modular
    // separation.
    bool open() {
        nb = 0;
        outer.n = cores[0].n = cores[1].n = labels.n = 0;
        outer.range(0, Z[0].a - 1);
        outer.range(Z[0].end() + 1, Z[1].a - 1);
        outer.range(Z[1].end() + 1, 2 * n - 1);
        labels.range(1, f.B - 1);
        labels.range(n - f.k + 1, n);
        for (int j = 0; j < 2; j++) {
            cores[j].range(Z[j].at(1, Z[j].L), Z[j].at(-1, Z[j].L));
        }
        for (int i = 0; i < 2; i++) {
            auto [j, s, z, e] = plan.acts[i];
            if (!s) {
                continue;
            }
            auto S = Z[j];
            if (!labels.drop(z)) {
                return false;
            }
            for (int t = e; t >= 0; t -= z) {
                outer.add(S.at(1, t));
                outer.add(S.at(-1, t));
                labels.add(S.D - 2 * t);
            }
        }
        for (int i = 0; i < 2; i++) {
            auto [j, s, z, first] = plan.acts[i];
            if (!s) {
                continue;
            }
            auto S = Z[j];
            if (!outer.drop(S.at(s, first))) {
                return false;
            }
            int r = ceilTo(S.L, first, z);
            if (!cores[j].drop(S.at(-s, r)) || !cores[j].drop(S.at(-s, r + z))) {
                return false;
            }
        }
        // Actual holes outside original wings.
        for (auto& w : P) {
            if (!w.s) {
                int x = w.t.value(H);
                if (!outer.drop(x)) {
                    blanks[nb++] = x;
                }
            }
        }
        plan.mj = jM;
        plan.md = plan.ms = plan.bj = plan.bd = plan.bs = plan.K = plan.x = plan.y = 0;
        if (jM < 0) {
            return labels.drop(dM);
        }
        if (u.m.fixed() && labels.drop(dM)) {
            plan.mj = -1;
            return true;
        }
        return true;
    }
    // To use step d in a strip, require that every affected rank avoids the other progressions.
    bool reserve(int j, int t, int d, bool bridge) {
        if (d >= f.B || !labels.has(d)) {
            return false;
        }
        if (bridge) {
            if (u.Q % (2 * d)) {
                return false;
            }
        } else if (u.m.fixed() ? (u.m.a * u.Q) % (2 * d) : u.m.q % (2 * d)) {
            return false;
        }
        for (auto a : plan.acts) {
            if (a.s && a.j == j && (t - a.first) % gcd(a.z, d) == 0) {
                return false;
            }
        }
        if (plan.relay && plan.acts[0].j == j) {
            if (d % 2 || ((t - P[0].t.rem(H, 2)) & 1)) {
                return false;
            }
            for (auto w : P) {
                if ((t - w.t.rem(H, d)) % d == 0) {
                    return false;
                }
            }
        }
        return true;
    }
    bool close(int j, int t, int d, int s, Sites& V, int shift = 0) {
        auto S = Z[j];
        int r = ceilTo(S.L, t, d);
        int x = S.at(s, r) + shift, y = S.at(-s, r - d) + shift;
        if (r > S.D - S.L || r - d < S.L - root[j].L || !V.drop(x) || V.has(y)) {
            return false;
        }
        V.add(y);
        return true;
    }
    bool canK(int j, int k) const {
        int k0 = k - H + H0;
        if (k0 < f.B || k0 > root[j].D) {
            return false;
        }
        if (u.m.le(1, k - H - 1, H0) || u.m.ge(1, k - H + 1, H0)) {
            return true;
        }
        return u.m.q && (k - dM) % u.m.q != 0;
    }
    bool finish(Sites A, Sites B, int x = -1, int y = -1) {
        if (budget <= 0) {
            return false;
        }
        Sites W = A;
        W.append(B);
        for (int i = 0; i < nb; i++) {
            if (!W.drop(blanks[i])) {
                return false;
            }
        }
        if (y >= 0 && !W.drop(y)) {
            return false;
        }
        if (--space <= 0) {
            budget = 0;
            return false;
        }
        if (preferred > 0 && space != preferred) {
            return false;
        }
        for (int t : outer) {
            if (t != x) {
                W.add(t);
            }
        }
        Sites F = labels;
        if (plan.md && !F.drop(plan.md)) {
            return false;
        }
        if (plan.bd && !F.drop(plan.bd)) {
            return false;
        }
        cnt.cover++;
        require(W.n == 2 * F.n, "residual cardinalities");
        sort(W.begin(), W.end());
        sort(F.begin(), F.end(), greater<int>());
        // By components, small lengths are bounded by sum of distances to the medians
        int maxsum = 0, span = 0;
        for (int i = 0; i < W.n;) {
            int j = i + 1;
            while (j < W.n && W[j] - W[i] < H / 2) {
                ++j;
            }
            for (int l = i; l < j; l++) {
                maxsum += abs(W[l] - W[(i + j) / 2]);
            }
            span = max(span, W[j - 1] - W[i]);
            i = j;
        }
        int shortsum = 0;
        for (int d : F) {
            if (d < f.B) {
                if (d > span) {
                    return false;
                }
                shortsum += d;
            }
        }
        if (shortsum > maxsum) {
            return false;
        }
        // support
        for (int d : F) {
            int l = 0, r = 1;
            while (r < W.n) {
                int v = W[r] - W[l];
                if (v == d) {
                    break;
                }
                if (v < d) {
                    r++;
                } else {
                    l++;
                }
            }
            if (r >= W.n) {
                return false;
            }
        }
        int L[90];
        cnt.exact++;
        budget--;
        int t = complete(F.n, W.x, F.x, L, bound);
        cnt.nodes += abs(t);
        if (t <= 0) {
            return false;
        }
        solution.clear();
        for (int a = 0; a < F.n; a++) {
            solution.emplace_back(F[a], L[a]);
        }
        return true;
    }
    bool try_bridge(const Sites& A, const Sites& B, bool dual) {
        if (!outer.n) {
            return false;
        }
        Sites W = A;
        W.append(B);
        for (int i = 0; i < nb; i++) {
            if (!W.has(blanks[i]) && !dual) {
                return false;
            }
        }
        for (int j = 0; j < 2; j++) {
            auto S = Z[j];
            if (dual) {
                if (plan.mj != j) {
                    continue;
                }
                bool busy = false;
                for (auto w : P) {
                    if (w.s && w.j == j) {
                        busy = true;
                    }
                }
                if (busy || !labels.has(1)) {
                    continue;
                }
            }
            for (int di = num - 1; di >= 0; di--) {
                int d = allowed[di];
                if (d >= f.B || !labels.has(d) || (dual ? d < 2 : d == plan.md)) {
                    continue;
                }
                if (u.Q % (2 * d)) {
                    continue;
                }
                if (!dual && plan.mj == j && gcd(d, plan.md) == 1) {
                    continue;
                }
                for (int x : active) {
                    for (int y : W) {
                        if (budget <= 0) {
                            return false;
                        }
                        int k = abs(y - x);
                        if (abs(k - H) > 100) {
                            continue;
                        }
                        int t = S.cut(k);
                        if (t < 0 || !canK(j, k)) {
                            continue;
                        }
                        if (!reserve(j, t, d, true)) {
                            continue;
                        }
                        if (!dual && plan.mj == j && (t - tM) % gcd(d, plan.md) == 0) {
                            continue;
                        }
                        if (dual && u.m.q && !u.m.ge(1, k - H + 1, H0) &&
                            (u.m.q % (2 * d) || (!u.m.le(1, k - H - 1, H0) && (t - tM) % d))) {
                            continue;
                        }
                        plan.bj = j;
                        plan.K = k - H;
                        plan.x = x;
                        plan.y = y;
                        plan.bd = d;
                        if (!dual) {
                            for (int s : {1, -1}) {
                                Sites C = j ? B : A;
                                if (!close(j, t, d, s, C)) {
                                    continue;
                                }
                                plan.bs = s;
                                if (finish(j ? A : C, j ? C : B, x, y)) {
                                    return true;
                                }
                            }
                        } else {
                            // Both cuts on an otherwise empty strip. First use step one, then step
                            // d.
                            for (int f0 : {1, -1}) {
                                for (int s : {1, -1}) {
                                    Sites C = j ? B : A;
                                    for (int& v : C) {
                                        v += f0;
                                    }
                                    if (!close(j, max(t, tM), d, s, C, f0)) {
                                        continue;
                                    }
                                    plan.md = 1;
                                    plan.ms = 2 * f0;
                                    plan.bs = s;
                                    if (finish(j ? A : C, j ? C : B, x, y)) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }
    int degree[30], outerPairs[30][30];
    Bag<30> active;
    bool possible(int mask, unsigned step1, unsigned step2, int& nodes) {
        if (!mask) {
            return true;
        }
        if (++nodes > 80) {
            return true;
        }
        int best = -1, cnt0 = 100;
        for (int C = mask; C; C &= C - 1) {
            int i = __builtin_ctz(C);
            int u = __builtin_popcount(mask & degree[i]);
            if (u < cnt0) {
                best = i;
                cnt0 = u;
            }
        }
        if (!cnt0) {
            return false;
        }
        int i = best;
        for (int w = degree[i] & mask; w; w &= w - 1) {
            int j = __builtin_ctz(w), ii = outerPairs[i][j];
            int t = ii / 32;
            assert(t <= 1);
            unsigned bit = 1u << (ii % 32);
            if ((t ? step2 : step1) & bit) {
                continue;
            }
            if (possible(mask ^ (1 << i) ^ (1 << j), t ? step1 : step1 | bit,
                         t ? step2 | bit : step2, nodes)) {
                return true;
            }
        }
        return false;
    }
    bool viable() {
        if (outer.n >= 30) {
            return false;
        }
        active.n = 0;
        for (int i = 0; i < outer.n; i++) {
            degree[i] = 0;
            for (int j = 0; j < outer.n; j++) {
                int d = abs(outer[i] - outer[j]);
                if (d && labels.has(d)) {
                    int si = find(labels.begin(), labels.end(), d) - labels.begin();
                    degree[i] |= 1 << j;
                    outerPairs[i][j] = si;
                }
            }
        }
        int U = (1 << outer.n) - 1;
        if (!(outer.n & 1)) {
            int g = 0;
            return possible(U, 0, 0, g);
        }
        for (int i = 0; i < outer.n; i++) {
            int g = 0;
            if (possible(U ^ (1 << i), 0, 0, g)) {
                active.add(outer[i]);
            }
        }
        return active.n;
    }
    bool solve(int maxcalls = 20) {
        if (!open() || !viable()) {
            return false;
        }
        budget = maxcalls;
        space = max(5, 10 * maxcalls);
        if (plan.mj < 0) {
            if (outer.n % 2 == 0) {
                return finish(cores[0], cores[1]);
            }
            return try_bridge(cores[0], cores[1], false);
        }
        if (outer.n % 2 == 1 && try_bridge(cores[0], cores[1], true)) {
            return true;
        }
        for (int i = num - 1; i >= 0 && budget > 0; i--) {
            int d = allowed[i];
            if (!reserve(jM, tM, d, false)) {
                continue;
            }
            for (int s : {1, -1}) {
                Sites C = cores[jM];
                plan.md = d;
                plan.ms = s;
                plan.bd = plan.bs = plan.bj = plan.x = plan.y = plan.K = 0;
                if (!close(jM, tM, d, s, C)) {
                    continue;
                }
                Sites& A = jM ? cores[0] : C;
                Sites& B = jM ? C : cores[1];
                if (outer.n % 2 == 0) {
                    if (finish(A, B)) {
                        return true;
                    }
                } else if (try_bridge(A, B, false)) {
                    return true;
                }
            }
        }
        return false;
    }
};
