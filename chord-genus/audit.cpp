// A direct enumeration of orientable rotation systems for the cubic
// backbone-plus-matching graph of Burns, Jonoska and Saito (2015), Section 2.
// No use of the short-arc construction or the triangle and matching tests.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
constexpr int limit = 7;
using Pairing = std::array<int, 2 * limit>;
using Summary = std::map<unsigned, std::uint64_t>;

std::string range_string(unsigned mask) {
    std::string s;
    for (int i = 0; i <= limit; ++i)
        if ((mask >> i) & 1u)
            s += static_cast<char>('0' + i);
    return s;
}

// Compare the cyclic mate arrays under all rotations and reflections.
bool representative(const Pairing &p, int m) {
    for (int d : {1, -1})
        for (int start = 0; start < m; ++start) {
            for (int i = 0; i < m; ++i) {
                int v = (start + d * i + m) % m;
                int u = (d * (p[v] - start) + m) % m;
                if (u < p[i])
                    return false;
                if (u > p[i])
                    break;
            }
        }
    return true;
}

unsigned enumerate(const Pairing &p, int n) {
    // Darts 3v, 3v+1 and 3v+2 point to the preceding vertex,
    // the following vertex and the chord mate, respectively.
    const int m = 2 * n;
    std::array<int, 6 * limit> reverse{}, face{};
    for (int v = 0; v < m; ++v) {
        reverse[3 * v] = 3 * ((v + m - 1) % m) + 1;
        reverse[3 * v + 1] = 3 * ((v + 1) % m);
        reverse[3 * v + 2] = 3 * p[v] + 2;
    }
    unsigned values = 0;
    for (unsigned choices = 0; choices < (1u << m); ++choices) {
        for (int v = 0; v < m; ++v) {
            const int r = 3 * v;
            const int shift = ((choices >> v) & 1u) ? 2 : 1;
            face[reverse[r]] = r + shift;
            face[reverse[r + 1]] = r + (shift + 1) % 3;
            face[reverse[r + 2]] = r + (shift + 2) % 3;
        }
        std::uint64_t seen = 0;
        int b = 0;
        for (int i = 0; i < 3 * m; ++i) {
            if ((seen >> i) & 1u)
                continue;
            ++b;
            int v = i;
            do {
                seen |= std::uint64_t{1} << v;
                v = face[v];
            } while (v != i);
        }
        if (b > n + 2 || (n + 2 - b) % 2)
            throw std::runtime_error("Invalid Euler characteristic");
        const int genus = (n + 2 - b) / 2;
        values |= 1u << genus;
    }
    return values;
}

// Each output line consists of the pairing, then the full
// set of genera as successive digits. The largest possible genus is four.
void match(int i, Pairing &p, int n, Summary &counts) {
    int m = 2 * n;
    while (i < m && p[i] >= 0)
        ++i;
    if (i == m) {
        if (!representative(p, m))
            return;
        unsigned mask = enumerate(p, n);
        ++counts[mask];
        for (int j = 0; j < m; ++j)
            std::cout << static_cast<char>('A' + p[j]);
        std::cout << " " << range_string(mask) << "\n";
        return;
    }
    for (int j = i + 1; j < m; ++j)
        if (p[j] < 0) {
            p[i] = j;
            p[j] = i;
            match(i + 1, p, n, counts);
            p[i] = p[j] = -1;
        }
}
} // namespace

int main() {
    for (int n = 1; n <= limit; ++n) {
        Pairing pairing;
        pairing.fill(-1);
        Summary counts;
        match(0, pairing, n, counts);
        std::cout.flush();
    }
}
