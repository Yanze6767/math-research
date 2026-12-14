"""Independent finite checks for X-rays of permutations. Requires Python 3.8+."""

from collections import Counter
from itertools import permutations
from math import factorial


def require(value, message):
    if not value:
        raise AssertionError(message)


def signature(p):
    """The sorted list of sums retains multiplicities."""
    return tuple(sorted(i + j for i, j in enumerate(p)))


def xray(p):
    counts = Counter(signature(p))
    return tuple(counts[s] for s in range(2 * len(p) - 1))


def longest_run(sums):
    best = length = 0
    previous = -2
    for s in sorted(set(sums)):
        length = length + 1 if s == previous + 1 else 1
        previous = s
        best = max(best, length)
    return best


def family(m):
    p = list(range(4 * m + 1))
    for r in range(m):
        i, j = m - 1 - r, m + 1 + 2 * r
        p[i], p[j] = j, i
        i, j = 4 * m - r, m + 2 * r
        p[i], p[j] = j, i
    return tuple(p)


def turn(p):
    return tuple(len(p) - 1 - j for j in reversed(p))


def enumerate_small():
    # The first seven singleton counts appear in Bebeacua et al., Section 3
    # (arXiv:math/0506334v1, p. 5, orders 2 to 7, plus the trivial order 1).
    prior = (1, 2, 4, 9, 20, 49, 114)
    print("All permutations, with no symmetry reduction")
    print("n   permutations   X-rays   singletons   longest singleton run   violations")
    total = 0
    for n in range(1, 10):
        unique = {}
        count = 0
        for p in permutations(range(n)):
            key = signature(p)
            unique[key] = None if key in unique else p
            count += 1
        require(count == factorial(n), ("permutations", n))
        total += count
        singles = {d: p for d, p in unique.items() if p is not None}
        require(all(p[p[i]] == i for p in singles.values() for i in range(n)),
                ("involutions", n))
        if n <= len(prior):
            require(len(singles) == prior[n - 1], ("published count", n))
        longest = max(map(longest_run, singles))
        failures = sorted(p for d, p in singles.items() if longest_run(d) >= 3)
        target = [] if n < 9 else sorted([family(2), turn(family(2))])
        require(failures == target, ("counterexamples", n))
        print(f"{n} {count:14} {len(unique):8} {len(singles):12} "
              f"{longest:23} {len(failures):12}")
        for p in failures:
            print("  permutation (one-based)", " ".join(str(j + 1) for j in p))
            print("  X-ray                  ", " ".join(map(str, xray(p))))
    print("Total permutations checked", total)


def certificate(m):
    n = 4 * m + 1
    p = family(m)
    require(sorted(p) == list(range(n)), ("permutation", m))
    require(all(p[p[i]] == i for i in range(n)), ("involution", m))
    expected = [0] * (2 * n - 1)
    expected[2*m:3*m] = [2] * m
    expected[5*m:6*m] = [2] * m
    expected[6*m] = 1
    require(xray(p) == tuple(expected), ("X-ray", m))
    require(longest_run(signature(p)) == m + 1, ("run", m))
    k = 8 * m * m + 1

    def weight(i):
        if i < m:
            return (2 * i + 1)**2 - k
        if i < 3 * m:
            return k - 2 * (i - 3 * m)**2
        if i == 3 * m:
            return 0
        return (2 * i - 6 * m)**2 - k

    def fee(s):
        if 2 * m <= s < 3 * m:
            return (2 * s - 6 * m + 1)**2
        if 5 * m <= s <= 6 * m:
            return (2 * s - 12 * m)**2
        return 2 * k + 1

    w = [weight(i) for i in range(n)]
    h = [fee(s) for s in range(2 * n - 1)]
    require(2 * sum(w) + sum(cost * x for cost, x in zip(h, expected)) == 0,
            ("objective", m))
    for i in range(n):
        for j in range(n):
            slack = w[i] + w[j] + h[i + j]
            require(slack >= 0 and (slack == 0) == (p[i] == j), ("cell", m, i, j))
    return n * n


if __name__ == "__main__":
    enumerate_small()
    cells = sum(certificate(m) for m in range(101))
    print("Certificate checks for 0 <= m <= 100, total cells", cells)
