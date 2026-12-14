#pragma once
// A bounded exact-cover search using Knuth's dancing links.
// See Donald E. Knuth, Dancing Links (2000), arXiv:cs/0011047.
// Each row is (length, left position, right position).
#include <algorithm>
#include <vector>
#include <cstdint>
#include <utility>
#include <cassert>

using namespace std;
// Search all columns, updates in reverse.
struct Cover {
    static const int MAX = 256;
    struct Entry {
        int tag, L, R, U, D;
    };

    vector<Entry> v;
    vector<int> out;
    int n, p, limit, spent;
    int sz[MAX];
    Cover(int m, int bound) : n(m), p(3 * m), limit(bound), spent(0) {
        v.reserve(p + 1 + 6 * m * m);
        out.resize(m, -1);
        assert(p < MAX);
        for (int i = 0; i <= p; i++) {
            v.push_back({i, i - 1, i + 1, i, i}), sz[i] = 0;
        }
        v[0].L = p;
        v[p].R = 0;
    }
    void add(int a, int b, int c) {
        int u = v.size();
        for (int i : {a + 1, b + 1, c + 1}) {
            int j = v.size(), k = v[i].U;
            v.push_back({i, j - 1, j + 1, k, i});
            v[k].D = v[i].U = j;
            sz[i]++;
        }
        v[u].L = u + 2;
        v[u + 2].R = u;
    }
    void cut(int i) {
        v[v[i].L].R = v[i].R;
        v[v[i].R].L = v[i].L;
        for (int j = v[i].D; j != i; j = v[j].D) {
            for (int k = v[j].R; k != j; k = v[k].R) {
                v[v[k].U].D = v[k].D;
                v[v[k].D].U = v[k].U;
                sz[v[k].tag]--;
            }
        }
    }
    void restore(int i) {
        for (int j = v[i].U; j != i; j = v[j].U) {
            for (int k = v[j].L; k != j; k = v[k].L) {
                sz[v[k].tag]++;
                v[v[k].U].D = v[v[k].D].U = k;
            }
        }
        v[v[i].L].R = v[v[i].R].L = i;
    }
    bool search() {
        int i = v[0].R;
        if (!i) {
            return true;
        }
        if (spent++ >= limit) {
            return false;
        }
        for (int c = v[i].R; c != 0 && sz[i] > 1; c = v[c].R) {
            if (sz[c] < sz[i]) {
                i = c;
            }
        }
        if (!sz[i]) {
            return false;
        }
        cut(i);
        for (int j = v[i].D; j != i; j = v[j].D) {
            int x = v[j].R, y = v[j].L;
            cut(v[x].tag);
            cut(v[y].tag);
            if (search()) {
                int t = (j - (p + 1)) / 3 * 3 + p + 1;
                out[v[t].tag - 1] = v[t + 1].tag - n - 1;
                return true;
            }
            restore(v[y].tag);
            restore(v[x].tag);
            if (spent >= limit) {
                break;
            }
        }
        restore(i);
        return false;
    }
};
int complete(int n, const int* U, const int* D, int* L, int bound) {
    if (!n) {
        return 1;
    }
    Cover c(n, bound);
    for (int i = 0; i < n; i++) {
        int k = 1;
        for (int j = 0; j < 2 * n; j++) {
            while (k < 2 * n && U[k] < U[j] + D[i]) {
                k++;
            }
            if (k == 2 * n) {
                break;
            }
            if (U[k] == U[j] + D[i]) {
                c.add(i, n + j, n + k);
            }
        }
        if (!c.sz[i + 1]) {
            return 0;
        }
    }
    if (!c.search()) {
        return -c.spent;
    }
    for (int i = 0; i < n; i++) {
        L[i] = U[c.out[i]];
    }
    return c.spent;
}
