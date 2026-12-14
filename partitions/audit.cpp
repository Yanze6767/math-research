// Independent arithmetic for Keith's rough-parts question.
// Compare p, A, B with the file produced by check.py. No floating-point arithmetic.
#include <array>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
using Table = std::vector<Z>;
constexpr int H = 4096, K = 255, N = 2054;

void insist(bool test) {
    if (!test)
        throw std::runtime_error("partition audit failed");
}

Z power(unsigned a, unsigned b) {
    Z z;
    mpz_ui_pow_ui(z.get_mpz_t(), a, b);
    return z;
}

// Given [z^j] z F'/F and F(0)=1, recover F.
Table integrate(const Table &d) {
    Table f(d.size());
    f[0] = 1;
    for (unsigned n = 1; n < d.size(); ++n) {
        for (unsigned j = 1; j <= n; ++j)
            f[n] += d[j] * f[n - j];
        insist(f[n] % n == 0);
        f[n] /= n;
    }
    return f;
}

Table ordinary() {
    Table sigma(H + 1);
    for (int j = 1; j <= H; ++j)
        for (int n = j; n <= H; n += j)
            sigma[n] += j;
    return integrate(sigma);
}

// Keith, Theorem 17 after removing k=0. Logarithmic derivative uses alternating powers.
Table distinct(const Table &p) {
    Table d(N + 1);
    for (int k = 1; k <= N; ++k) {
        Z term = k * p[k];
        for (int n = k; n <= N; n += k) {
            d[n] += term;
            term *= -p[k];
        }
    }
    return integrate(d);
}

// Keith, Theorem 18. Direct expansion of each (1-z^k)^(-p[k]).
Table odd(const Table &p) {
    Table b(N + 1);
    b[0] = 1;
    for (int k = 1; k <= N; k += 2) {
        const Table old = b;
        Z mult = 1;
        for (int j = 1; j * k <= N; ++j) {
            mult *= p[k] + j - 1;
            insist(mult % j == 0);
            mult /= j;
            for (int n = j * k; n <= N; ++n)
                b[n] += mult * old[n - j * k];
        }
    }
    return b;
}

struct Row {
    int x, h;
    unsigned long end;
    unsigned long sum_floor;
};

void certificates(const Table &p) {
    const std::array<Row, 4> rows{{{80, 164, 4000, 4572},
                                   {83, 357, 20000, 26069},
                                   {87, 1210, 400000, 810660},
                                   {94, 25274, 68719476736UL, 250004841125UL}}};
    insist(power(99, 16) > 2 * power(94, 16));
    insist(200 * power(99, H + 1) < power(100, H + 1));
    const Z unit = power(2, 512);
    for (size_t i = 0; i < rows.size(); ++i) {
        auto [x, h, end, s] = rows[i];
        // Round x^k up on a fixed dyadic lattice, then multiply exactly.
        Z upper = unit, product = 1;
        for (int k = 1; k <= H; ++k) {
            upper = (upper * x + 99) / 100;
            product *= unit + p[k] * upper;
        }
        insist((product << 2) < power(2, 512 * H + h));
        // Evaluate the odd polynomial by Horner's rule with exact rationals.
        mpq_class total = 0;
        for (int j = K; j >= 1; --j) {
            if (j % 2)
                total += j * p[j];
            total *= x;
            total /= 100;
        }
        insist(total >= s && total < s + 1 && s >= end);
        if (i + 1 < rows.size()) {
            auto next = rows[i + 1];
            const unsigned m = end - K + 1;
            insist(power(next.x, m) > (power(x, m) << (next.h - h)));
        }
    }
}

int main() try {
    auto p = ordinary(), a = distinct(p), b = odd(p);
    for (int i = 0; i <= H; ++i) {
        int n;
        Z v, u, w;
        insist(bool(std::cin >> n >> v) && n == i && p[n] == v);
        if (n > N)
            continue;
        insist(bool(std::cin >> u >> w) && a[n] == u && b[n] == w);
        if (n < 2)
            insist(u == w);
        else if (n < 1126)
            insist(u > w);
        else
            insist(u < w);
        if (n < 1181)
            insist(2 * u > w);
        else
            insist(2 * u < w);
        if (n >= 1800)
            insist(w * power(4, n) > (power(5, n) << 164));
    }
    std::cin >> std::ws;
    insist(std::cin.eof());
    certificates(p);
    std::cout << "Independent GMP audit: 4097 ordinary counts, 2055 pairs, 4 interval "
                 "certificates.\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
