// Print a word from the same rules as the certificate generator.
// This program takes one-based p,q. No hints or precomputed files are needed.
#include "expand.hpp"
#include "search.hpp"
#include "small.hpp"

struct Constructor {
    Strategy s;
    Input u;
    explicit Constructor(Input t) : u(t) {}
    vector<int> build(Case c, const Witness& w) const {
        require(audit::check(c, w.layout, w.links), "invalid construction");
        return expand::word(u, c, w);
    }
    vector<int> follow(Case c, int depth, const Tree& t) const {
        if (t.leaf) {
            return build(c, *t.leaf);
        }
        auto list = children(c, depth);
        for (size_t i = 0; i < list.size(); i++) {
            if (u.matches(list[i])) {
                return follow(list[i], depth + 1, t.children.at(i));
            }
        }
        throw logic_error("uncovered subdivision");
    }
    // The entire proof allows reuse across roots. For a single input, first
    // try just its path. If necessary, reconstruct its table for reuse.
    vector<int> path(Case c, int depth) {
        Solver a(c, s.cnt);
        if ((!depth && attempt(a, s.basic)) || s.tryLevel(a, depth)) {
            return build(c, *s.proof(a));
        }
        if (depth == 5) {
            return {};
        }
        for (auto v : children(c, depth)) {
            if (u.matches(v)) {
                return path(v, depth + 1);
            }
        }
        throw logic_error("missing case");
    }
    vector<int> make() {
        int H = u.n / 2;
        Grid g(2 * ((H - 50) % 24) + u.n % 2);
        auto index = [&](const Vec& v, int k) {
            for (size_t i = 0; i < v.size(); ++i) {
                if (v[i].contains(k, H)) {
                    return int(i);
                }
            }
            throw logic_error("outside grid");
        };
        int i = index(g.ps, u.p), j = index(g.ps, u.q);
        Val m = g.ms[index(g.ms, u.m)];
        bool flip = !g.valid(i, j);
        if (flip) {
            u = u.flip();
            int t = g.mirror[j];
            j = g.mirror[i];
            i = t;
        }
        Case root = g.root(i, j, m);
        require(g.needed(i, j, m) && u.matches(root), "invalid root");
        auto ans = path(root, 0);
        if (ans.empty()) {
            auto table = s.generate(g, m);
            ans = follow(root, 0, table.at(i * g.N + j));
        }
        if (flip) {
            reverse(ans.begin(), ans.end());
        }
        return ans;
    }
};
vector<int> construct(Input a) {
    require(a.allowed(), "positions must satisfy 1 <= p < q <= 2n and 1 <= m <= n");
    if ((a.m + a.p + a.q + a.n / 2) % 2) {
        return {};
    }
    vector<int> v = a.n < 100 ? small::make_word(a.n, {a.m, a.p, a.q}) : Constructor(a).make();
    if (!v.empty()) {
        a.check(v);
    }
    return v;
}

int main(int argc, char** argv) try {
    require(argc == 5, "usage: construct n m p q");
    auto number = [](string t) {
        require(!t.empty() && t.size() <= 8 && t.find_first_not_of("0123456789") == string::npos,
                "expected a positive integer");
        return stoi(t);
    };
    Input a{number(argv[1]), number(argv[2]), number(argv[3]) - 1, number(argv[4]) - 1};
    require(a.n <= 10000000, "printer limit is n=10000000");
    auto w = construct(a);
    if (w.empty()) {
        cout << "No solution\n";
        return 0;
    }
    cout << "Word:";
    for (int x : w) {
        cout << " " << x;
    }
    cout << "\n";
    return 0;
} catch (const exception& e) {
    cerr << e.what() << "\n";
    return 1;
}
