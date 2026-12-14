// Independent coverage audit. Usage: audit patterns.txt witnesses.txt
// Check directly that every supplied k has k-1 digitwise below n-1.
// Enumerate the surviving words without the Python token/trie algorithm.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
constexpr int L = 105, extra = 64;
using Bits = std::bitset<L>;

void require(bool condition, const char *message) {
    if (!condition)
        throw std::runtime_error(message);
}

Z power(int b, unsigned e) {
    Z y;
    mpz_ui_pow_ui(y.get_mpz_t(), b, e);
    return y;
}
Z modpow(int b, const Z &e, const Z &m) {
    Z y, x(b);
    mpz_powm(y.get_mpz_t(), x.get_mpz_t(), e.get_mpz_t(), m.get_mpz_t());
    return y;
}
const Z limit = power(3, L);
const Z modulus = 9 * power(3, L + extra);

struct Pattern {
    Bits positive, twice;
    bool occurs(const Bits &one, const Bits &two) const {
        return (positive & one) == positive && (twice & two) == twice;
    }
};
// Buckets by largest nonzero trit and its multiplicity.
std::array<std::array<std::vector<Pattern>, 2>, L> rules;
std::array<Z, L> place;
std::vector<Z> remaining;

void load(std::istream &file) {
    std::string row;
    while (std::getline(file, row)) {
        std::istringstream in(row);
        std::string indices, rest;
        Z e;
        require(bool(in >> indices >> e) && !(in >> rest) && e > 0, "invalid rule");
        std::replace(indices.begin(), indices.end(), ',', ' ');
        std::istringstream parts(indices);
        Z m(0);
        Pattern p;
        int last = -1, j;
        while (parts >> j) {
            require(j >= 0 && j < L && j >= last && !p.twice[j], "invalid trit");
            if (p.positive[j])
                p.twice.set(j);
            p.positive.set(j);
            m += place[j];
            last = j;
        }
        require(parts.eof() && last >= 0, "empty or invalid indices");
        const Z k = 9 * m + 1 + m % 2;
        require(k > 2 && k < 9 * limit && k % 2 == 1, "bad universal k");
        require(modpow(2, e, k) == 1, "invalid exponent");
        while (e % 2 == 0)
            e /= 2;
        while (e % 3 == 0)
            e /= 3;
        const Z y = 1 + modpow(2, e, k);
        require(gcd(y, k) == 1, "invalid gcd");
        const int bucket = p.twice[last] ? 1 : 0;
        // In this bucket the current digit is already at least the required size.
        p.positive.reset(last);
        p.twice.reset(last);
        rules[last][bucket].push_back(p);
    }
    require(file.eof(), "read error");
}

// Append a new nonzero trit. Test ALL patterns ending there by direct inclusion.
void enumerate(int start, const Z &word, Bits one, Bits two) {
    remaining.push_back(word);
    for (int j = start; j < L; ++j) {
        for (int d = 1; d <= 2; ++d) {
            const auto &r = rules[j][d - 1];
            if (std::any_of(r.begin(), r.end(),
                            [&](const Pattern &p) { return p.occurs(one, two); }))
                break;
            Bits a = one, b = two;
            a.set(j);
            if (d == 2)
                b.set(j);
            enumerate(j + 1, word + d * place[j], a, b);
        }
    }
}

// Precompute eight ternary digits in eight separate two-bit slots.
// Digit 0 -> 00, 1 -> 01, 2 -> 11, so inclusion is a tritwise comparison.
constexpr unsigned chunk = 6561;
std::array<unsigned, chunk> digits;
void verify(const Z &word, const Z &t, const Z &k) {
    require(1 <= t && t <= limit && k > 2 && k < modulus, "out of range");
    require(mpz_sizeinbase(k.get_mpz_t(), 2) <= 6 * t, "index outside band");
    Z a = modpow(64, t, modulus) + 1;
    if (word >= 0)
        require((a - 2) % (9 * limit) == 9 * word, "incorrect low word");
    Z b = k - 1;
    while (b != 0) {
        unsigned ai = mpz_tdiv_q_ui(a.get_mpz_t(), a.get_mpz_t(), chunk);
        unsigned bi = mpz_tdiv_q_ui(b.get_mpz_t(), b.get_mpz_t(), chunk);
        require((digits[ai] & digits[bi]) == digits[bi], "ternary borrow");
    }
    Z residue = modpow(64, t, k) + 2;
    require(gcd(residue, k) == 1, "witness not coprime");
}

int main(int argc, char **argv) try {
    require(argc == 3, "usage: audit patterns.txt witnesses.txt");
    std::ifstream input(argv[1]), witnesses(argv[2]);
    require(input && witnesses, "cannot open inputs");
    require(9 * limit < power(64, L + 1), "invalid cutoff");
    for (int i = 0; i < L; ++i)
        place[i] = power(3, i);
    for (unsigned i = 1; i < chunk; ++i)
        digits[i] = 4 * digits[i / 3] + ((1u << (i % 3)) - 1);
    load(input);
    enumerate(0, 0, {}, {});
    std::sort(remaining.begin(), remaining.end());
    require(std::adjacent_find(remaining.begin(), remaining.end()) == remaining.end(),
            "duplicate survivor");
    std::vector<Z> received;
    Z word, t, k;
    for (int i = 1; i <= L; ++i) {
        require(bool(witnesses >> word >> t >> k) && word == -1 && t == i,
                "missing small exponent");
        verify(word, t, k);
    }
    for (size_t i = 0; i < remaining.size(); ++i) {
        require(bool(witnesses >> word >> t >> k) && word >= 0, "missing row");
        verify(word, t, k);
        received.push_back(word);
    }
    witnesses >> std::ws;
    require(witnesses.eof(), "extra witness data");
    std::sort(received.begin(), received.end());
    require(received == remaining, "survivor lists do not agree");
    std::cout << "Independent C++ audit: " << L << " small exponents and "
              << remaining.size() << " surviving words, all witnesses valid.\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
