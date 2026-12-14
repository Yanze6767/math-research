// g++ -std=c++17 -O3 verify.cpp -lgmpxx -lgmp -o verify && ./verify
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z = mpz_class;
using V = std::vector<Z>;
constexpr int N = 900, M = 20;
struct Counts {
    V f, t;
};
void check(bool ok) {
    if (!ok)
        throw std::logic_error("verification failed");
}
void divide(Z &x, int n) {
    check(mpz_divisible_ui_p(x.get_mpz_t(), n));
    mpz_divexact_ui(x.get_mpz_t(), x.get_mpz_t(), n);
}
void addmul(Z &a, const Z &x, const Z &y) {
    mpz_addmul(a.get_mpz_t(), x.get_mpz_t(), y.get_mpz_t());
}
// The nth coefficients of F and T are forest and tree counts.
// h[k] counts multisets of k possibly empty forests. The logarithmic
// derivatives in Section 6 use d[n] = sum_{j|n} j*t[j], and similarly s[n].
// m=0 denotes the unrestricted model.
Counts count(int m) {
    V t(N + 1), f(N + 1), d(N + 1), w(N + 1), s(N + 1);
    std::vector<V> h(m + 1, V(N + 1));
    for (auto &row : h)
        row[0] = 1;
    f[0] = 1;
    for (int n = 1; n <= N; n++) {
        t[n] = h[m][n - 1];
        for (int k = n; k <= N; k += n)
            d[k] += n * t[n];
        for (int j = 1; j <= n; j++)
            addmul(f[n], d[j], f[n - j]);
        divide(f[n], n);
        w[n] = n * f[n];
        if (n == N)
            break;
        if (!m) {
            for (int k = n; k <= N; k += n)
                s[k] += w[n];
            for (int j = 1; j <= n; j++)
                addmul(h[0][n], s[j], h[0][n - j]);
            divide(h[0][n], n);
        } else {
            h[1][n] = f[n];
            for (int k = 2; k <= m; k++) {
                if (k > n) {
                    h[k][n] = h[k - 1][n];
                    continue;
                }
                for (int i = 1; i <= k; i++)
                    for (int j = 1; i * j <= n; j++)
                        addmul(h[k][n], w[j], h[k - i][n - i * j]);
                divide(h[k][n], n);
            }
        }
    }
    return {f, t};
}
void verify(int m, const Counts &lo, const Counts &hi) {
    // Last index with t[n] < 2*f[n-1] for each m >= 3.
    int end = m == 3 ? 11 : (m == 4 ? 9 : 8);
    std::cout << "m=" << m << (m == M ? "+" : "") << "   t[n]^2 > t[n-1]*t[n+1] at"
              << std::flush;
    for (int n = 1; n <= N; n++) {
        if (m == 2) {
            check(hi.t[n] < 2 * lo.f[n - 1]);
            if (n >= 2)
                check(hi.t[n] < 4 * lo.t[n - 1] && hi.f[n] < 4 * lo.f[n - 1]);
        } else {
            check(hi.t[n] < 3 * lo.f[n - 1]);
            if (n <= end)
                check(hi.t[n] < 2 * lo.f[n - 1]);
            else
                check(lo.t[n] > 2 * hi.f[n - 1]);
        }
        if (n == N)
            break;
        check(lo.f[n - 1] * lo.f[n + 1] > hi.f[n] * hi.f[n]);
        if (n >= 2) {
            if (n == 3 || (n == 5 && m != 3) || (n == 7 && m == 2)) {
                check(hi.t[n - 1] * hi.t[n + 1] < lo.t[n] * lo.t[n]);
                std::cout << " " << n;
            } else
                check(lo.t[n - 1] * lo.t[n + 1] > hi.t[n] * hi.t[n]);
        }
    }
    std::cout << "   OK" << std::endl;
}
void dump(std::ofstream &out, int m, const Counts &c) {
    for (int n = 1; n <= N; n++)
        out << m << " " << n << " " << c.f[n] << " " << c.t[n] << "\n";
}
int main(int argc, char **argv) {
    if (argc > 2)
        throw std::invalid_argument("Usage: verify [counts.txt]");
    std::ofstream out;
    if (argc == 2) {
        out.open(argv[1]);
        check(out.good());
    }
    auto top = count(0);
    if (out.is_open())
        dump(out, 0, top);
    for (int m = M; m >= 2; m--) {
        auto c = count(m);
        if (out.is_open())
            dump(out, m, c);
        // For m >= M, check each inequality in the least favorable direction.
        verify(m, c, m == M ? top : c);
        if (m == 3)
            std::cout << "m=3: t11, f10, t12, f11 = " << c.t[11] << " " << c.f[10] << " "
                      << c.t[12] << " " << c.f[11] << std::endl;
    }
    if (out.is_open()) {
        out.close();
        check(out.good());
    }
    std::cout << "Verified through index " << N << " (central indices < " << N << ").\n";
}
