#pragma once
// Direct certificate search for orders below 100, with no use of the strip construction.
// Compile with a compiler providing unsigned 128-bit integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

namespace small {
constexpr int limit = 100;
struct Word {
    // start[d] is the first position of the pair at distance d.
    // There is no condition on the unused entry start[m].
    array<uint8_t, limit> start{};
};
struct Instance {
    int m, p, q;
};
using Mask = __uint128_t;
Mask bit(int i) {
    return Mask(1) << i;
}
int low(Mask a) {
    uint64_t b = a;
    return b ? __builtin_ctzll(b) : 64 + __builtin_ctzll(uint64_t(a >> 64));
}
int high(Mask a) {
    uint64_t b = a >> 64;
    return b ? 127 - __builtin_clzll(b) : 63 - __builtin_clzll(uint64_t(a));
}
int count(Mask a) {
    return __builtin_popcountll(uint64_t(a)) + __builtin_popcountll(uint64_t(a >> 64));
}

// Read only the alleged witness. Every successful instance is checked here.
void check(int n, Instance v, const Word& w) {
    Mask seen[2] = {};
    for (int d = 0; d <= n; d++) {
        if (d != v.m) {
            int i = d ? w.start[d] : v.p;
            int j = d ? i + d : v.q;
            if (!(0 <= i && i < j && j < 2 * n)) {
                throw logic_error("out-of-range pair");
            }
            for (int x : {i, j}) {
                seen[x % 2] |= bit(x / 2);
            }
        }
    }
    if (seen[0] != bit(n) - 1 || seen[1] != bit(n) - 1) {
        throw logic_error("occupied positions");
    }
}

// Backtracking for individual witnesses. The branch order may vary between attempts.
// A timeout is never accepted as a proof of impossibility.
struct Search {
    uint32_t state = 14398217;
    uint32_t next() {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    }
    int budget;
    bool run(Mask even, Mask odd, Mask lengths, Word& word) {
        if (!lengths) {
            return true;
        }
        if (--budget < 0) {
            return false;
        }
        int best = 2 * limit + 1, d = 0;
        Mask left = 0, right = 0;
        for (Mask rem = lengths; rem;) {
            int k = high(rem);
            rem ^= bit(k);
            Mask a = even & ((k % 2 ? odd : even) >> (k / 2));
            Mask b = odd & ((k % 2 ? even : odd) >> ((k + 1) / 2));
            int c = count(a) + count(b);
            if (c < best) {
                if (!c) {
                    return false;
                }
                d = k;
                best = c;
                left = a;
                right = b;
                if (best == 1 || best >= 40) {
                    break;
                }
            }
        }
        while (left || right) {
            uint32_t coin = next();
            int z = !left || (right && (coin & 32));
            Mask& options = z ? right : left;
            int index = (coin & 1) ? high(options) : low(options);
            options ^= bit(index);
            int i = 2 * index + z, j = i + d;
            Mask a = even, b = odd;
            (i % 2 ? b : a) ^= bit(i / 2);
            (j % 2 ? b : a) ^= bit(j / 2);
            if (run(a, b, lengths ^ bit(d), word)) {
                word.start[d] = i;
                return true;
            }
            if (budget < 0) {
                return false;
            }
        }
        return false;
    }
    bool find(int n, Instance v, Word& w, int bound) {
        Mask a = bit(n) - 1, b = a;
        for (int i : {v.p, v.q}) {
            (i % 2 ? b : a) ^= bit(i / 2);
        }
        budget = bound;
        return run(a, b, (bit(n + 1) - 2) ^ bit(v.m), w);
    }
};

int audit(int n, Instance requested = {}, Word* answer = nullptr) {
    if (n < 1 || n >= limit) {
        throw invalid_argument("order");
    }
    const int L = 2 * n;
    vector<Instance> cases;
    vector<int> lookup(n * L * L, -1);
    auto id = [&](int m, int p, int q) -> int& {
        if (p > q) {
            swap(p, q);
        }
        return lookup[((m - 1) * L + p) * L + q];
    };
    for (int p = 0; p < L; p++) {
        for (int q = p + 1; q < L; q++) {
            for (int m = 1; m <= n; m++) {
                if ((p + q + m + n / 2) % 2) {
                    continue;
                }
                id(m, p, q) = int(cases.size());
                cases.push_back({m, p, q});
            }
        }
    }
    int total = int(cases.size());
    auto record = [&](Instance v, const Word& w) {
        check(n, v, w);
        if (answer && requested.m == v.m && requested.p == v.p && requested.q == v.q) {
            *answer = w;
        }
    };
    Search search;
    if (n < 7) {
        int yes = 0;
        for (auto v : cases) {
            Word w;
            if (search.find(n, v, w, 1000000)) {
                record(v, w);
                yes++;
            } else {
                if (search.budget < 0) {
                    throw logic_error("incomplete small search");
                }
                if (v.p + v.q < L) {
                    cout << "Exception " << n << " " << v.m << " " << v.p + 1 << " " << v.q + 1
                         << "\n";
                }
            }
        }
        cout << "Order " << n << " verified " << yes << " of " << total << "\n";
        return yes;
    }
    // One placement often supplies many others. Walk between triples by shifting
    // a pair into a vacancy or inserting the missing length and vacating a pair.
    vector<Word> words(total);
    vector<int> stack, stamp(total, -1);
    int verified = 0;
    for (int pass = 0; pass < 3 && verified < total; pass++) {
        auto push = [&](int m, int p, int q, const Word& w) {
            int t = id(m, p, q);
            if (t < 0) {
                throw logic_error("inadmissible transition");
            }
            if (stamp[t] >= pass) {
                return;
            }
            if (stamp[t] < 0) {
                record(cases[t], w);
                verified++;
            }
            stamp[t] = pass;
            stack.push_back(t);
            words[t] = w;
        };
        for (int i = 0; i < total; i++) {
            if (stamp[i] < 0) {
                Word w;
                if (search.find(n, cases[i], w, 400)) {
                    auto [m, p, q] = cases[i];
                    push(m, p, q, w);
                    break;
                }
            }
        }
        while (!stack.empty()) {
            int t = stack.back();
            stack.pop_back();
            auto [m, p, q] = cases[t];
            Word w = words[t];
            int letter[2 * limit];
            letter[p] = letter[q] = 0;
            for (int d = 1; d <= n; d++) {
                if (d != m) {
                    int i = w.start[d], j = i + d;
                    letter[i] = letter[j] = d;
                    if (i - d == p || i - d == q) {
                        w.start[d] = i - d;
                        push(m, i - d == p ? q : p, j, w);
                    } else if (j + d == p || j + d == q) {
                        w.start[d] = j;
                        push(m, j + d == p ? q : p, i, w);
                    }
                    w.start[d] = i;
                }
            }
            for (int a : {p, q}) {
                for (int b : {a - m, a + m}) {
                    if (0 <= b && b < L && letter[b]) {
                        int d = letter[b], i = w.start[d], z = (i == b ? i + d : i);
                        w.start[m] = min(a, b);
                        push(d, p + q - a, z, w);
                    }
                }
            }
            if (stamp[id(m, L - 1 - q, L - 1 - p)] < pass) {
                for (int d = 1; d <= n; d++) {
                    if (d != m) {
                        w.start[d] = L - 1 - d - w.start[d];
                    }
                }
                push(m, L - 1 - q, L - 1 - p, w);
            }
        }
    }
    for (int i = 0; i < total; i++) {
        if (stamp[i] < 0) {
            Word w;
            bool found = false;
            for (int t = 0; !found && t < 4000; t++) {
                found = search.find(n, cases[i], w, 350);
            }
            if (!found) {
                throw logic_error("witness search incomplete");
            }
            record(cases[i], w);
            verified++;
        }
    }
    if (verified != total) {
        throw logic_error("case count");
    }
    return total;
}
} // namespace small

namespace small {
vector<int> make_word(int n, Instance v) {
    Search s;
    Word w;
    if (n < 7) {
        if (!s.find(n, v, w, 1000000)) {
            if (s.budget < 0) {
                throw logic_error("incomplete search");
            }
            return {};
        }
    } else {
        bool ok = false;
        for (int i = 0; i < 4000 && !ok; i++) {
            ok = s.find(n, v, w, 350);
        }
        if (!ok) {
            audit(n, v, &w);
        }
    }
    check(n, v, w);
    vector<int> result(2 * n);
    for (int d = 1; d <= n; d++) {
        if (d != v.m) {
            int i = w.start[d];
            result[i] = result[i + d] = d;
        }
    }
    return result;
}
} // namespace small
