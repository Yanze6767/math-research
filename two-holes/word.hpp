#pragma once
#include "model.hpp"

// Independent check of a concrete word. A zero is a vacancy.
// Internally positions are always zero-based.
struct Input {
    int n, m, p, q;
    bool allowed() const { return 1 <= n && 1 <= m && m <= n && 0 <= p && p < q && q < 2 * n; }
    bool matches(const Case& v) const {
        int h = n / 2;
        return n % 2 == v.e && h >= v.h0 && (h - v.h0) % v.Q == 0 && v.m.contains(m, h) &&
               v.p.contains(p, h) && v.q.contains(q, h);
    }
    Input flip() const { return {n, m, 2 * n - 1 - q, 2 * n - 1 - p}; }
    void check(const vector<int>& word) const {
        require(allowed() && int(word.size()) == 2 * n, "invalid input or word length");
        vector<int> first(n + 1, -1);
        for (int i = 0; i < 2 * n; i++) {
            int d = word[i];
            if (i == p || i == q) {
                require(d == 0, "missing vacancy");
                continue;
            }
            require(1 <= d && d <= n && d != m, "unexpected letter");
            if (first[d] == -1) {
                first[d] = i;
            } else {
                require(first[d] >= 0 && i - first[d] == d, "distance or multiplicity");
                first[d] = -2;
            }
        }
        for (int d = 1; d <= n; d++) {
            if (d != m) {
                require(first[d] == -2, "incomplete word");
            }
        }
    }
};
