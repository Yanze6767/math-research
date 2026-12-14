#pragma once
#include "cases.hpp"
#include "solver.hpp"
#include "audit.hpp"

// No search cutoff is used to certify infeasibility.
// A failed search can only trigger refinement or abort the proof.
vector<Form> allforms(const vector<int>& Bs, const vector<int>& Ks) {
    vector<Form> fs;
    for (int B : Bs) {
        for (int k : Ks) {
            for (int a = 0; a < 2 * k; a++) {
                for (int c = 0; c < 2 * k - a; c++) {
                    for (int r = 0; r < 2; r++) {
                        fs.push_back({k, r, a, c, B});
                    }
                }
            }
        }
    }
    return fs;
}

struct Pass {
    int vmax, cap, depth;
    vector<Form> forms;
    vector<pair<int, int>> pairs;
    Pass(vector<int> Bs, vector<int> Ks, int z, int d, int c = 1, int e = 100)
        : vmax(d), cap(c), depth(e) {
        forms = allforms(Bs, Ks);
        stable_sort(forms.begin(), forms.end(), [](Form v, Form w) {
            auto cost = [](Form v) {
                int g = 2 * v.k - 1 - v.a - v.c;
                return v.k * 9 + abs(v.a - v.c) + abs(g - v.k);
            };
            return cost(v) < cost(w);
        });
        for (int x : {0, 1, 2, 3, 4, 6, 8, 12, 16, 24}) {
            for (int y : {0, 1, 2, 3, 4, 6, 8, 12, 16, 24}) {
                if (x > z || y > z || (x && x == y)) {
                    continue;
                }
                pairs.emplace_back(x, y);
            }
        }
    }
};
using Plans = vector<Pass>;
Plans make_base() {
    Plans r;
    r.emplace_back(vector<int>{13, 7}, vector<int>{2, 1, 3}, 6, 12, 1, 80);
    r.emplace_back(vector<int>{10, 9, 12, 13}, vector<int>{4, 5, 3, 2, 1}, 6, 12, 3, 120);
    return r;
}
// An optional sequence of hints speeds up generation. A hint encodes a layout,
// a pair of strides, a choice of first ranks, and the number of remaining
// attempts when the residual exact cover was found. Hints never enter verify.cpp.
struct Hints {
    istream* input = nullptr;
    ostream* output = nullptr;
    void save(int n) {
        if (output) {
            (*output) << n << "\n";
        }
    }
} hints;
void initialize(Solver& s, const Pass& set) {
    s.bound = set.depth;
    s.num = 0;
    for (int d = 1; d <= set.vmax; d++) {
        if (s.u.Q % d == 0) {
            s.allowed[s.num++] = d;
        }
    }
}
bool probe(Solver& s, const Pass& set, int start) {
    initialize(s, set);
    pair<int, int> constrained[110];
    int wl = 0;
    bool aligned = s.u.p.q && s.u.q.q && s.u.p.a == s.u.q.a;
    if (aligned) {
        for (auto [i, j] : set.pairs) {
            if (!i || !j || s.u.p.q % (2 * i) || s.u.q.q % (2 * j)) {
                continue;
            }
            int g = gcd(i, j), delta = s.u.p.s - s.u.q.s;
            if (g <= 1) {
                continue;
            }
            if (delta % g == 0 && (delta % 4 || 4 % g == 0 || i % 2 || j % 2)) {
                continue;
            }
            constrained[wl++] = {i, j};
        }
        if (!wl) {
            return false;
        }
    }
    for (const auto& f : set.forms) {
        if (!s.fit(f)) {
            continue;
        }
        bool same = s.P[0].s && s.P[1].s && s.P[0].j == s.P[1].j;
        bool yes = aligned && same && s.P[0].s == s.P[1].s;
        int nr = yes ? wl : set.pairs.size();
        for (int index = 0; index < nr; index++) {
            auto [i, j] = yes ? constrained[index] : set.pairs[index];
            if (bool(i) != bool(s.P[0].s) || bool(j) != bool(s.P[1].s) || i >= f.B || j >= f.B) {
                continue;
            }
            if ((i && (s.u.Q % (2 * i) || s.P[0].t.q % (2 * i))) ||
                (j && (s.u.Q % (2 * j) || s.P[1].t.q % (2 * j)))) {
                continue;
            }
            if (same && gcd(i, j) <= 1) {
                continue;
            }
            for (int b : {3, 1, 2, 0}) {
                if ((!i && (b & 1)) || (!j && (b & 2))) {
                    continue;
                }
                if (s.act(i, j, b) && s.solve(set.cap)) {
                    int row = start + int(&f - set.forms.data());
                    int col = int(find(set.pairs.begin(), set.pairs.end(), pair{i, j}) -
                                  set.pairs.begin());
                    hints.save((((row * 100 + col) * 4 + b) * 64) + s.space);
                    return true;
                }
            }
        }
    }
    return false;
}
bool attempt(Solver& s, const Plans& plan) {
    if (hints.input) {
        int h;
        require(bool(*hints.input >> h) && h >= 0, "invalid hint");
        if (h == 0) {
            return false;
        }
        s.preferred = h % 64;
        h /= 64;
        int v = h % 4;
        h /= 4;
        int idx = h % 100;
        h /= 100;
        for (auto& p : plan) {
            if (h >= int(p.forms.size())) {
                h -= int(p.forms.size());
                continue;
            }
            initialize(s, p);
            auto [i, j] = p.pairs.at(idx);
            require(s.fit(p.forms.at(h)) && bool(i) == bool(s.P[0].s) &&
                        bool(j) == bool(s.P[1].s) && (!i || s.u.Q % (2 * i) == 0) &&
                        (!j || s.u.Q % (2 * j) == 0) && s.act(i, j, v) && s.solve(p.cap),
                    "hint did not reproduce");
            return true;
        }
        throw logic_error("unknown layout");
    }
    int start = 0;
    for (auto& v : plan) {
        if (probe(s, v, start)) {
            return true;
        }
        start += int(v.forms.size());
    }
    hints.save(0);
    return false;
}
bool hard_gap(const Case& u) {
    return u.p.q && u.q.q && u.p.a == u.q.a && (u.p.s - u.q.s) % 6 == 0;
}
struct Strategy {
    Plans basic, medium, res48, strong48, strong96, close96;
    Counters cnt;
    Strategy() {
        basic = make_base();
        medium.emplace_back(vector<int>{13, 7, 9, 10, 12}, vector<int>{6, 7, 4, 3, 5, 2}, 6, 12, 4,
                            150);
        medium.emplace_back(vector<int>{14, 15, 17, 19, 21}, vector<int>{1, 2, 3, 4}, 12, 12, 2,
                            130);
        res48.emplace_back(vector<int>{25}, vector<int>{1, 2, 3}, 12, 24, 2, 160);
        res48.emplace_back(vector<int>{13, 17}, vector<int>{1, 2, 3}, 12, 24, 2, 140);
        res48.emplace_back(vector<int>{25}, vector<int>{4, 5}, 12, 24, 3, 200);
        res48.emplace_back(vector<int>{19, 21, 23, 24, 26, 27, 29, 31}, vector<int>{1, 2, 3}, 12,
                           24, 2, 180);
        strong48.emplace_back(vector<int>{25}, vector<int>{1, 2, 3, 4, 5, 6}, 12, 24, 4, 250);
        strong48.emplace_back(vector<int>{13, 17, 19, 21, 23}, vector<int>{1, 2, 3, 4}, 12, 24, 3,
                              160);
        strong96.emplace_back(vector<int>{49}, vector<int>{1, 2, 3, 4}, 24, 48, 3, 220);
        strong96.emplace_back(vector<int>{25}, vector<int>{1, 2, 3, 4}, 24, 48, 2, 180);
        strong96.emplace_back(vector<int>{33, 35, 37, 39, 41}, vector<int>{1, 2, 3, 4}, 24, 48, 2,
                              180);
        close96.emplace_back(vector<int>{49, 25, 27, 29, 31}, vector<int>{1, 2, 3, 4, 5, 6, 7, 8},
                             24, 48, 6, 500);
        close96.emplace_back(vector<int>{15, 17, 19, 21, 23, 33, 35, 37, 39, 41},
                             vector<int>{1, 2, 3, 4, 5, 6}, 24, 48, 4, 300);
        close96.emplace_back(vector<int>{8, 9, 10, 11, 12, 13, 14},
                             vector<int>{8, 7, 6, 5, 4, 3, 2, 1}, 12, 24, 4, 2000);
    }

    bool tryLevel(Solver& s, int level) {
        const auto& u = s.u;
        bool hard = hard_gap(u), shortage = hard && u.m.fixed() && u.m.a == 0;
        int diff = u.p.s - u.q.s, d = u.m.b;
        switch (level) {
        case 0:
            return !hard && attempt(s, medium);
        case 1:
            return !hard && (attempt(s, basic) || attempt(s, medium));
        case 2:
            if (shortage && (d == 12 || d == (diff % 12 == 0 ? 6 : 4))) {
                return false;
            }
            return attempt(s, res48);
        case 3:
            if (shortage && (d == 12 || d == 6) && diff % 8 == 0) {
                return false;
            }
            return attempt(s, strong48);
        case 4:
            return attempt(s, strong96);
        case 5:
            return attempt(s, close96);
        default:
            throw logic_error("invalid depth");
        }
    }
    static shared_ptr<const Witness> proof(Solver& s) {
        return make_shared<Witness>(Witness{s.plan, move(s.solution)});
    }
    Tree solve(const Case& u, int level) {
        Solver s(u, cnt);
        if (tryLevel(s, level)) {
            return {proof(s), {}};
        }
        if (level >= 5) {
            cerr << "Unresolved " << u << endl;
            throw logic_error("search incomplete");
        }
        Tree T;
        for (auto v : children(u, level)) {
            T.children.push_back(solve(v, level + 1));
        }
        return T;
    }

    // Several roots can admit the same construction. The verifier still
    // checks each one, including all of the displacements and the free pairs.
    vector<Tree> generate(const Grid& g, Val m) {
        int N = g.N;
        vector<Tree> T(N * N);
        vector<int> order;
        for (int k : {0, 1}) {
            for (int i = 0; i < N; i++) {
                if (int(g.ps[i].fixed()) == k) {
                    order.push_back(i);
                }
            }
        }
        for (int i : order) {
            for (int j : order) {
                if (T[i * N + j].leaf || !g.needed(i, j, m)) {
                    continue;
                }
                Case u = g.root(i, j, m);
                if (hard_gap(u)) {
                    continue;
                }
                Solver s(u, cnt);
                if (!attempt(s, basic)) {
                    continue;
                }
                auto p = proof(s);
                T[i * N + j].leaf = p;
                auto compatible = [&](int pos, int k) {
                    vector<int> same;
                    auto [side, sg, z, f] = s.plan.acts[k];
                    if (!sg) {
                        same.push_back(pos);
                        return same;
                    }
                    for (int h : order) {
                        if ((g.ps[h].pick(g.H) - g.ps[pos].pick(g.H)) % (2 * z)) {
                            continue;
                        }
                        auto w = locate(g.ps[h], u, s.root);
                        if (w.j == side && w.s == sg) {
                            same.push_back(h);
                        }
                    }
                    return same;
                };
                auto A = compatible(i, 0), C = compatible(j, 1);
                for (int a : A) {
                    for (int b : C) {
                        if (!T[a * N + b].leaf && g.needed(a, b, m)) {
                            if (audit::check(g.root(a, b, m), p->layout, p->links)) {
                                T[a * N + b].leaf = p;
                            }
                        }
                    }
                }
            }
        }
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++) {
                if (!T[i * N + j].leaf && g.needed(i, j, m)) {
                    T[i * N + j] = solve(g.root(i, j, m), 0);
                }
            }
        }
        return T;
    }
};
