// Independent product expansion. Reads the table emitted by ./verify <path>.
// g++ -O3 -std=c++17 product.cpp -lgmpxx -lgmp -o product
#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z = mpz_class;
using Row = std::vector<Z>;
void require(bool ok) {
    if (!ok)
        throw std::logic_error("mismatch");
}
constexpr int N = 900;
// Multiply series by (1-z^s)^(-a), indexing by total size.
void layer(Row &r, int s, const Z &a) {
    Z c = 1;
    Row old = r;
    for (int j = 1; j * s <= N; j++) {
        c = c * (a + j - 1) / j;
        for (int i = 0; i <= N - j * s; i++)
            mpz_addmul(r[i + j * s].get_mpz_t(), old[i].get_mpz_t(), c.get_mpz_t());
    }
}
void run(int m) {
    Row forest(N + 1);
    std::vector<Row> group(m + 1, Row(N + 1));
    forest[0] = group[0][0] = 1;
    for (int s = 1; s <= N; s++) {
        int supplied_m, index;
        Z f, t;
        require(bool(std::cin >> supplied_m >> index >> f >> t));
        require(m == supplied_m && index == s);
        Z trees = 0;
        for (int k = 0; k <= m; k++)
            trees += group[k][s - 1];
        require(trees == t);
        layer(forest, s, trees);
        require(f == forest[s]);
        if (m == 0)
            layer(group[0], s, f);
        else {
            // group[k] now counts exactly k nonempty forests.
            // Descend in k to keep the source row unchanged within this layer.
            for (int k = m; k >= 1; k--) {
                Z c = 1;
                for (int j = 1; j <= k && j * s <= N; j++) {
                    c = c * (f + j - 1) / j;
                    int last = std::min(N - j * s, (k - j) * (s - 1));
                    for (int i = k - j; i <= last; i++)
                        mpz_addmul(group[k][i + j * s].get_mpz_t(),
                                   group[k - j][i].get_mpz_t(), c.get_mpz_t());
                }
            }
        }
    }
    std::cout << "Product check m=" << m << ": all " << N << " pairs agree." << std::endl;
}
int main() {
    run(0);
    for (int m = 20; m >= 2; m--)
        run(m);
    std::cin >> std::ws;
    require(std::cin.eof());
}
