"""First missing representation count in base beta = 2 + sqrt(2).

Question: Kala & Zindulka, arXiv:2305.16688v2, Section 4, Question 2.
Run with no arguments for a complete Python verification. The optional output
path receives one example for each count, in ascending order (count, A, B).
"""

import sys
from collections import defaultdict
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O.")

GAP = 3109
# Maximum necessary values of t = floor(a_0/2), indexed by h.
CAPS = (0, 3, 15, 63, 255, 15, 5, 3, 1, 1)


def paths(h, t, width, extend):
    """Count a subset of the legal inverse moves, independent of interior digits."""
    counts = {(0, y): 1 for y in range(1, t + 1)}
    for _ in range(h - 1):
        nxt = defaultdict(int)
        for (x, y), number in counts.items():
            for z in range(1, min(width, (4 * y - x) // 2) + 1):
                nxt[y, z] += number
        counts = nxt
    # w_h = 1. To allow another 1 on the right, require w_{h-1} <= 2.
    bound = 2 if extend else 4
    return sum(v for (x, y), v in counts.items() if y == 1 and x <= bound)


def bounds():
    long = paths(10, 1, 8, False)
    extendible = paths(11, 1, 8, True)
    assert min(long, extendible) > GAP
    print("Length 10 lower bound, length >= 11 lower bound:", long, extendible)
    short = []
    for h, cap in enumerate(CAPS[1:], 1):
        if h <= 4:
            assert cap == 4**h - 1
        else:
            lower = paths(h, cap + 1, 32, False)
            assert lower > GAP
            short.append(lower)
    print("Lower bounds past the t cutoffs for h = 5..9:", *short)


# beta**j = U[j] * beta - 2 * U[j-1], j >= 1.
U = [0, 1]
for _ in range(13):
    U.append(4 * U[-1] - 2 * U[-2])
for j in range(2, len(U)):
    assert U[j - 1] ** 2 - U[j] * U[j - 2] == 2 ** (j - 2)


@lru_cache(maxsize=300000)
def count(j, b, k):
    """Count tails d_2,...,d_j with sum U_i d_i <= b and sum U_{i-1} d_i >= k.

    Return the smaller of the exact answer and GAP+1.
    """
    if k < 0:
        return count(j, b, 0)
    if j == 2:
        return min(GAP + 1, max(0, b // 4 - k + 1))
    # After taking d copies at j, no smaller part has efficiency above
    # U[j-2]/U[j-1]. Use that necessary condition to skip impossible d.
    det = 2 ** (j - 2)
    lo = max(0, (k * U[j - 1] - b * U[j - 2] + det - 1) // det)
    hi = b // U[j]
    total = 0
    for d in range(hi, lo - 1, -1):
        total += count(j - 1, b - d * U[j], k - d * U[j - 1])
        if total > GAP:
            return GAP + 1
    return total


def representations(a, b):
    """Independent of any normal-form rules. The target is a+b*beta."""
    assert b >= 0 and U[-1] > b
    j = 2
    while U[j + 1] <= b:
        j += 1
    return count(j, b, -(a // 2))


def main():
    bounds()
    found = {1: (0, 0)}
    assert representations(0, 0) == 1
    planned = 0
    for h, cap in enumerate(CAPS[1:], 1):
        # Deliberately include noncanonical words. Count them in actual
        # integer coordinates, with no restriction to the original degree.
        for prefix in product(range(4), repeat=h):
            for top in range(1, 4):
                digits = prefix + (top,)
                b = sum(d * U[j] for j, d in enumerate(digits, 1))
                shift = sum(d * U[j - 1] for j, d in enumerate(digits, 1))
                for t in range(1, cap + 1):
                    a = 2 * (t - shift)
                    val = representations(a, b)
                    assert val > 0 and val != GAP
                    if val > GAP:
                        # Adding two 1's injects these into the next t.
                        break
                    found.setdefault(val, (a, b))
        planned += 3 * 4**h * cap
        print(f"h <= {h}: {len(found)} positive counts below {GAP}")
    assert set(found) == set(range(1, GAP))
    print("Candidate box size before monotonic pruning:", planned)
    print("Smallest missing positive count:", GAP)
    if len(sys.argv) == 2:
        with open(sys.argv[1], "w", encoding="ascii") as f:
            for v in range(1, GAP):
                a, b = found[v]
                print(v, a, b, file=f)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: check.py [example-output-file]")
    main()
