// Independent coordinate recursion for beta^2 = 4*beta - 2, beta = 2+sqrt(2).
// Check every integer A for each 0 <= B <= 322845, without any word enumeration.
// Input rows: requested_count A B. Counts are saturated at 3110.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int gap = 3109;
constexpr int max_b = 322845;
std::vector<std::vector<int>> values(max_b + 1);

void require(bool test) {
    if (!test)
        throw std::runtime_error("coordinate verification failed");
}

int number(int a, int b) {
    require(0 <= b && b <= max_b && !values[b].empty());
    if (!b)
        return a >= 0 ? 1 : 0;
    const int start = a >= 0 ? 0 : (1 - a) / 2;
    // For this b the row stores partial sums for s = top, top-1, ..., 0.
    const auto &row = values[b];
    const int offset = row[0] - start;
    if (offset < 0)
        return 0;
    if (offset + 1 >= int(row.size())) {
        require(row.back() == gap + 1);
        return gap + 1;
    }
    return row[1 + offset];
}

void all_coordinates() {
    values[0] = {0, 1};
    std::vector<bool> seen(gap + 1);
    seen[1] = true;
    int top = 0;
    // top = floor(b / beta). The test below uses only integer squares.
    for (int b = 1; b <= max_b; ++b) {
        auto &row = values[b];
        while (top + 1 <= b && 2LL * (b - top - 1) * (b - top - 1) >= 1LL * b * b)
            ++top;
        row.push_back(top);
        require(0 <= top && top < b);
        int sum = 0;
        for (int s = top; s >= 0; --s) {
            sum = std::min(gap + 1, sum + number(b - 4 * s, s));
            row.push_back(sum);
            require(sum != gap);
            if (sum > gap)
                break;
            seen[sum] = true;
        }
    }
    for (int n = 1; n < gap; ++n)
        require(seen[n]);
}

// Count the short strings in reverse order. A final right neighbor 1
// ensures we may append any number of 1's. The other right boundary is 0.
int tails(int left_to_choose, int here, int right) {
    if (left_to_choose == 1)
        return here == 1 && 2 * right <= 4;
    int n = 0;
    for (int left = 1; left <= 8 && left + 2 * right <= 4 * here; ++left)
        n += tails(left_to_choose - 1, left, here);
    return n;
}

int main() try {
    require(tails(10, 1, 0) == 3677 && tails(11, 1, 1) == 5989);
    int u = 0, v = 1, limit = 0;
    for (int j = 1; j <= 10; ++j) {
        limit += 3 * v;
        const int w = 4 * v - 2 * u;
        u = v;
        v = w;
    }
    require(limit == max_b);
    all_coordinates();
    // One of the endpoint checks in actual integer coordinates.
    // 2 + beta^11 has constant coefficient 2-2*U_10 and B=U_11.
    require(number(2 - 2 * u, v) > gap);
    std::cout << "Coordinate recursion: all A, 0 <= B <= " << max_b
              << ", smallest missing positive count " << gap << ".\n";
    for (int i = 1; i < gap; ++i) {
        int request, a, b;
        require(bool(std::cin >> request >> a >> b) && request == i);
        require(number(a, b) == i);
    }
    std::cin >> std::ws;
    require(std::cin.eof());
    std::cout << "Examples checked independently: " << gap - 1 << ".\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
