"""Exact finite part of the comparison asked by Keith, arXiv:2612.09320v1.

A excludes the empty component. Theorem 17 with its k=0 factor counts 2*A.
Usage: python3 partitions/check.py [temporary-coefficient-file]
"""

import sys

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O.")

H = 4096
K = 255
START = 1800
LAST = START + K - 1
# x = numerator / 100, log2 upper exponent h, last n, transition step d
ROWS = [
    (80, 164, 4000, 19),
    (83, 357, 20000, 15),
    (87, 1210, 400000, 9),
    (94, 25274, 2**36, None),
]


def ordinary():
    p = [1] + [0] * H
    for k in range(1, H + 1):
        for n in range(k, H + 1):
            p[n] += p[n - k]
    return p


def coefficients(p):
    # Keith, Thms 17 and 18, with the constant factor 2 removed from Thm 17.
    a = [1] + [0] * LAST
    for k in range(1, LAST + 1):
        for n in range(LAST, k - 1, -1):
            a[n] += p[k] * a[n - k]
    # Logarithmic derivative of the odd-size product.
    s = [0] * (LAST + 1)
    for k in range(1, LAST + 1, 2):
        for n in range(k, LAST + 1, k):
            s[n] += k * p[k]
    b = [1]
    for n in range(1, LAST + 1):
        value, rem = divmod(sum(s[j] * b[n - j] for j in range(1, n + 1)), n)
        assert rem == 0
        b.append(value)
    return a, b


def finite(a, b):
    assert a[0] == b[0] == a[1] == b[1] == 1
    for n in range(LAST + 1):
        if n >= 2:
            assert a[n] != b[n] and (a[n] > b[n]) == (n < 1126)
        assert 2 * a[n] != b[n] and (2 * a[n] > b[n]) == (n < 1181)
    x, h, _, _ = ROWS[0]
    for n in range(START, LAST + 1):
        assert b[n] * x**n > (1 << h) * 100**n
    print("Exact comparison for n = 0 through", LAST)
    print("A = B at n = 0, 1. First A < B at n = 1126. First 2A < B at n = 1181.")
    for n in (1125, 1126, 1180, 1181):
        print(f"n = {n}, floor(10^6 B/A) = {10**6 * b[n] // a[n]}")
    print("Base interval for B:", START, "through", LAST)


def floor_sum(p, x):
    return sum(k * p[k] * x**k * 100 ** (K - k) for k in range(1, K + 1, 2)) // (100**K)


def product_upper(p, x):
    # Start with 2^100. Round upward to an integer AFTER each multiplication.
    z = 1 << 100
    num = den = 1
    for k in range(1, H + 1):
        num *= x
        den *= 100
        z += (z * p[k] * num + den - 1) // den
    return z


def intervals(p):
    assert H == 64**2 and 99**16 > 2 * 94**16
    assert 200 * 99 ** (H + 1) < 100 ** (H + 1)
    assert START > K and LAST < ROWS[0][2]
    print("x, h, floor(S), endpoint")
    for i, (x, h, end, d) in enumerate(ROWS):
        assert 0 < x <= 94
        assert 4 * product_upper(p, x) < 1 << (h + 100)
        s = floor_sum(p, x)
        assert s >= end
        print(f"{x}/100, {h}, {s}, {end}")
        if i + 1 < len(ROWS):
            y, g, stop, _ = ROWS[i + 1]
            assert y > x and g > h and stop > end
            assert y**d >= 2 * x**d
            assert end - K >= d * (g - h)
    assert ROWS[-1][2] == 2**36


def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: check.py [temporary-coefficient-file]")
    p = ordinary()
    a, b = coefficients(p)
    finite(a, b)
    intervals(p)
    if len(sys.argv) == 2:
        with open(sys.argv[1], "w", encoding="ascii") as out:
            for n, count in enumerate(p):
                print(n, count, *((a[n], b[n]) if n <= LAST else ()), file=out)


if __name__ == "__main__":
    main()
