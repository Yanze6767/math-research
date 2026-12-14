// Generate certificates. No search decisions are needed by verify.cpp.
#include "search.hpp"
#include "certificate.hpp"
#include <unordered_map>
#include <fstream>

struct Writer {
    unordered_map<const Witness*, int> known;
    void operator()(int i) { cout << " " << i; }
    void tree(const Tree& t) {
        if (!t.leaf) {
            cout << "-1\n";
            for (const Tree& v : t.children) {
                tree(v);
            }
            return;
        }
        auto [it, fresh] = known.emplace(t.leaf.get(), int(known.size()) + 1);
        if (!fresh) {
            cout << it->second << "\n";
            return;
        }
        cout << 0;
        Witness w = *t.leaf;
        fields(*this, w);
        cout << "\n";
    }
};

int main(int argc, char** argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    ofstream file;
    if (argc >= 3 && string(argv[argc - 1]) == "--guided") {
        --argc;
        hints.input = &cin;
    } else if (argc >= 4 && string(argv[argc - 2]) == "--record") {
        file.open(argv[argc - 1]);
        require(bool(file), "cannot open hint file");
        hints.output = &file;
        argc -= 2;
    }
    Selection s(argc, argv);
    Grid g(s.group);
    Strategy search;
    for (int k = 0; k < 41; k++) {
        if (s.includes(k)) {
            auto m = g.ms[k];
            auto table = search.generate(g, m);
            Writer out;
            cout << s.group << " " << k << "\n";
            for (int i = 0; i < g.N; i++) {
                for (int j = 0; j < g.N; j++) {
                    if (g.needed(i, j, m)) {
                        out.tree(table[i * g.N + j]);
                    }
                }
            }
            cout.flush();
            require(bool(cout), "output error");
        }
    }
    if (hints.input) {
        cin >> ws;
        require(cin.eof() && !cin.bad(), "trailing or unread hints");
    }
    if (hints.output) {
        file.close();
        require(bool(file), "hint output error");
    }
    return 0;
} catch (const exception& e) {
    cerr << "Search failed: " << e.what() << "\n";
    return 1;
}
