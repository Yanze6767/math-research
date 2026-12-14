#pragma once
#include "geometry.hpp"
#include "word.hpp"
#include <deque>

// Constructive counterparts of the mathematical lemmas. All concrete words
// go through Input::check. The symbolic proof has no dependence on examples.
namespace expand {
vector<int> swing(int h, int b) {
    struct Step {
        int kind, a, M;
    };
    vector<Step> trace;
    vector<int> v;
    for (;;) {
        require(h >= 1 && b >= 0 && (h != 3 || b != 1), "impossible displacement");
        int M = h + 2 * b - 1;
        if (!b) {
            v.resize(M, 0);
            break;
        }
        if (h == 3 && b == 4) {
            v = {0, 0, 4, 4, -1, -1, -1, 3, 0, 0};
            break;
        }
        if (h == 4 && b == 3) {
            v = {1, 1, -2, 5, 1, -1, 1, -1, 1};
            break;
        }
        if (h == 6 && b == 1) {
            v = {2, 0, -2, 0, 2, -1, 1};
            break;
        }
        if (h > b + 2) {
            trace.push_back({0, b, M});
            h -= b + 2;
        } else if (h % 2) {
            int A = M / 2;
            trace.push_back({1, A, M});
            b = (h - 1) / 2;
            h = A + 1 - h;
        } else {
            int A = (M + 1) / 2;
            trace.push_back({2, A, M});
            b = h / 2 - 1;
            h = A + 2 - h;
        }
    }
    // Rebuild in a deque so that all the non-reflecting steps together cost O(M).
    deque<int> t(v.begin(), v.end());
    while (!trace.empty()) {
        auto [r, a, M] = trace.back();
        trace.pop_back();
        if (!r) {
            t.push_front(-a);
            t.push_front(-a);
            for (int j = 0; j < a; j++) {
                t.push_front(2);
            }
        } else {
            reverse(t.begin(), t.end());
            for (int& x : t) {
                x = r - x;
            }
            t.push_back(r == 1 ? a + 1 : 1 - a);
            for (int j = a; j < M; j++) {
                t.push_back(r - 1);
            }
        }
        require(int(t.size()) == M, "displacement size");
    }
    return {t.begin(), t.end()};
}

vector<int> word(Input u, const Case& c, const Witness& w) {
    require(u.allowed() && u.matches(c), "outside the class");
    int H = u.n / 2;
    auto& P = w.layout;
    auto bands = frame(u.n, P.f);
    vector<int> ans(2 * u.n, 0);
    auto pair_at = [&](int i, int j) {
        if (i > j) {
            swap(i, j);
        }
        require(0 <= i && i < j && j < 2 * u.n && !ans[i] && !ans[j],
                "overlapping or invalid pair");
        ans[i] = ans[j] = j - i;
    };
    auto rank = [&](int i) {
        auto [j, s, d, f] = P.acts[i];
        int p = i ? u.q : u.p;
        return (p - bands[j].at(s, 0)) * s;
    };
    for (int i : {0, 1}) {
        auto [j, s, d, f] = P.acts[i];
        if (!s) {
            continue;
        }
        int t = rank(i) + (P.relay ? (i ? 2 : -2) * s : 0);
        auto band = bands[j];
        int M = (band.L - 1 - f) / d;
        int b = (t - f) / (2 * d), h = M + 1 - 2 * b;
        require(t == f + 2 * b * d, "incorrect phase");
        auto a = swing(h, b);
        auto site = [&](int side, int k) { return band.at(side, f + (M + 1 - k) * d); };
        for (int k = 1; k <= M; k++) {
            pair_at(site(s, k + a[k - 1]), site(-s, k - a[k - 1]));
        }
        pair_at(site(-s, b - 1), site(-s, b));
    }
    int bridge = H + P.K;
    for (int j : {0, 1}) {
        auto z = bands[j];
        bool dbl = abs(P.ms) == 2 && P.mj == j;
        int m = P.md && P.mj == j ? z.cut(u.m) : -1;
        int B = P.bd && P.bj == j ? z.cut(bridge) : -1;
        if (dbl && m > B) {
            swap(m, B);
        }
        for (int t = 0; t < z.L; t++) {
            bool taken = false;
            for (auto a : P.acts) {
                if (a.s && a.j == j && (t - a.first) % a.z == 0) {
                    taken = true;
                }
            }
            if (taken) {
                continue;
            }
            int delta = 0;
            if (P.relay && j == P.acts[0].j) {
                int x = rank(0), y = rank(1);
                if (x > y) {
                    swap(x, y);
                }
                if (t == x || t == y || (x - 1 <= t && t <= y + 1 && (t - x) % 2)) {
                    int v = t <= x ? -1 : t >= y ? 1 : (t - x) % 4 == 1 ? 2 : -2;
                    delta = P.acts[0].s * v;
                }
            }
            auto skip = [&](int T, int d, int s) {
                if (T < 0 || t < T || (t - T) % d) {
                    return false;
                }
                if (t == T) {
                    pair_at(z.at(s, t) + delta, z.at(s, t + d) + delta);
                    return true;
                }
                delta += d * s;
                return false;
            };
            if (skip(m, P.md, dbl ? P.ms / 2 : P.ms) || skip(B, P.bd, P.bs)) {
                continue;
            }
            pair_at(z.at(1, t) + delta, z.at(-1, t) + delta);
        }
    }
    auto decode = [&](int n) {
        int b = c.base();
        return n + (n + b / 2) / b * (H - b);
    };
    if (P.bd) {
        pair_at(decode(P.x), decode(P.y));
    }
    for (auto [d, x] : w.links) {
        pair_at(decode(x), decode(x) + decode(d));
    }
    u.check(ans);
    return ans;
}
} // namespace expand
