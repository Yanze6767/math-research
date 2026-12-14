#pragma once
#include "model.hpp"

// A certificate is a stream of signed decimal integers. Its header lists
// the slab and label index. Within a label, trees follow lexicographic order
// of the two hole indices. Tag -1 requests the prescribed partition. Tag 0
// defines the next witness. A positive tag reuses that witness by index.
// The same field list drives output and bounded input.
template <class IO> void fields(IO& io, Witness& w) {
    auto& p = w.layout;
    auto& f = p.f;
    io(f.k);
    io(f.rev);
    io(f.a);
    io(f.c);
    io(f.B);
    for (Move& a : p.acts) {
        io(a.j);
        io(a.s);
        io(a.z);
        io(a.first);
    }
    int flag = int(p.relay);
    io(flag);
    require(flag == 0 || flag == 1, "relay flag");
    p.relay = flag;
    io(p.mj);
    io(p.md);
    io(p.ms);
    io(p.bj);
    io(p.bd);
    io(p.bs);
    io(p.K);
    io(p.x);
    io(p.y);
    int count = int(w.links.size());
    io(count);
    require(count >= 0 && count <= 80, "invalid number of closing pairs");
    w.links.resize(count);
    for (auto& e : w.links) {
        io(e.first);
        io(e.second);
    }
}
struct Selection {
    int group, label;
    Selection(int argc, char** argv) {
        require(argc == 2 || argc == 3, "expected a slab index and optionally a label index");
        auto index = [](string s, int limit) {
            require(!s.empty() && s.size() <= 2 &&
                        s.find_first_not_of("0123456789") == string::npos,
                    "expected index");
            int k = stoi(s);
            require(k >= 0 && k < limit, "index out of range");
            return k;
        };
        group = index(argv[1], 48);
        label = argc == 3 ? index(argv[2], 41) : -1;
    }
    bool includes(int a) const { return label == -1 || label == a; }
};
