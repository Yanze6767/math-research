// The independent all-orders check. No search code is linked.
#include "audit.hpp"
#include "cases.hpp"
#include "certificate.hpp"
#include "expand.hpp"

struct Statistics {
    long long roots = 0, leaves[6] = {}, relays = 0, swings = 0, bridges = 0, dual = 0;
    void show(int g) const {
        cout << "Slab " << g << " roots " << roots << " leaves";
        for (auto n : leaves) {
            cout << " " << n;
        }
        cout << " swings " << swings << " relays " << relays << " bridges " << bridges << " double "
             << dual << "\n";
    }
};
struct Reader {
    vector<Witness> known;
    Statistics& stats;
    explicit Reader(Statistics& t) : stats(t) {}
    void operator()(int& x) {
        require(bool(cin >> x) && x >= -50000 && x <= 50000, "missing or invalid integer");
    }
    int number() {
        int x;
        (*this)(x);
        return x;
    }
    void verify(const Case& v, int depth) {
        require(0 <= depth && depth <= 5, "invalid subdivision depth");
        int tag = number();
        if (tag == -1) {
            auto parts = children(v, depth);
            require(!parts.empty(), "empty subdivision");
            for (auto c : parts) {
                verify(c, depth + 1);
            }
            return;
        }
        if (tag == 0) {
            Witness w{};
            fields(*this, w);
            known.push_back(move(w));
            tag = int(known.size());
        }
        require(1 <= tag && tag <= int(known.size()), "invalid reference");
        auto& w = known[tag - 1];
        auto& p = w.layout;
        if (!audit::check(v, p, w.links)) {
            cerr << "Rejected " << v << " " << p << "\n";
            throw logic_error("invalid symbolic construction");
        }
        // Cross-check two ordinary instances, separate from the all-orders argument.
        for (int H : {v.h0, v.h0 + 2 * v.Q}) {
            if (empty_at(v, H)) {
                continue;
            }
            Input t{v.n(H), H == v.h0 ? v.m.pick(H) : v.m.last(H), v.p.pick(H), v.q.last(H)};
            if (t.allowed()) {
                expand::word(t, v, w);
            }
        }
        stats.leaves[depth]++;
        stats.relays += p.relay;
        stats.swings += bool(p.acts[0].s) + bool(p.acts[1].s);
        stats.bridges += bool(p.bd);
        stats.dual += abs(p.ms) == 2;
    }
};
int main(int argc, char** argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Selection s(argc, argv);
    Grid g(s.group);
    Statistics totals;
    for (int k = 0; k < 41; k++) {
        if (s.includes(k)) {
            Reader reader(totals);
            require(reader.number() == s.group && reader.number() == k, "unexpected header");
            auto m = g.ms[k];
            for (int i = 0; i < g.N; i++) {
                for (int j = 0; j < g.N; j++) {
                    if (g.needed(i, j, m)) {
                        totals.roots++;
                        reader.verify(g.root(i, j, m), 0);
                    }
                }
            }
        }
    }
    cin >> ws;
    require(cin.eof() && !cin.bad(), "trailing data or read error");
    totals.show(s.group);
    return 0;
} catch (const exception& e) {
    cerr << "Verification failed: " << e.what() << "\n";
    return 1;
}
