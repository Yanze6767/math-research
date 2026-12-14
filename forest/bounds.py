"""Rational certificates for numerical estimates in the proof. Run python3 bounds.py."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O")


def e(x, upper=True):
    # 0 <= x <= 2, first omitted term times 2 bounds the tail
    assert 0 <= x <= 2
    s = sum(x**j / factorial(j) for j in range(21))
    return s + 2 * x**21 / factorial(21) if upper else s


def L(x):
    assert 0 < x < 1
    return sum(x**j / j for j in range(2, 21)) + x**21 / (21 * (1 - x))


def h(B, m):
    return sum((B - 1) ** j / factorial(j) for j in range(m + 1))


def moment(B, m, k):
    """Derivative in u at B = exp(u). Use m=0 for the unrestricted upper bound."""
    # (B d/dB)^k h_m(B)
    c = [[1], [0, 1], [0, 1, 1], [0, 1, 3, 1], [0, 1, 7, 6, 1]][k]
    return sum(
        s * B**j * (h(B, m - j) if m else e(B - 1))
        for j, s in enumerate(c)
        if not m or j <= m
    )


# Section 1. Majorants in the small disk.
w = Q("0.08")
assert e(Q("1.25") * (w + L(w))) < Q("1.12")
assert e(Q("1.12") * (w + L(w))) < 1 + Q("1.25") * w
assert Q("1.12") * (1 + w * Q("1.6") / (1 - w)) < Q("1.3")
assert Q("1.1") * Q("1.3") / (1 - w) < Q("1.6")
assert 1 / e(Q("0.30")) > Q("0.74")


# Sections 2–4. Row 4 covers every m >= 4.
def check_row(m):
    two = m == 2
    r, b = (Q("0.28"), Q("0.71")) if two else (Q("0.26"), Q("0.65"))
    B = e(b)
    Bl = e(b, False)
    A = e(B - 1) if not two else h(B, 2)
    C = Q("1.25") * L(r)
    R = Q("1.12") * L(r)
    assert R < Q("0.055")

    def err(A):
        if two:
            return R + r**3 * Q("1.25") / 2, Q("1.3") * r / (1 - r) + r * r * (
                Q("1.25") / 2 + Q("1.6")
            )
        return (
            R + r * A * (e(C) - 1),
            Q("1.3") * r / (1 - r) + A * (e(C) - 1 + r * e(C) * Q("1.6") * r / (1 - r)),
        )

    E0, D0 = err(1)
    E, D = err(A)
    assert E0 < Q("0.069") and D0 < Q("0.69")
    assert E < (Q("0.069") if two else Q("0.081")) and D < Q("0.98")
    assert r + E0 < Q("0.35")
    assert r * h(1 / e(Q("0.30"), False), 2) + E0 < Q("0.30")
    cap = Q("0.789") if two else Q("0.731")
    assert r * A + E < cap and cap**2 - b * b < Q("0.12")
    assert cap < Q("0.35") + Q("0.65") * b
    assert B < (Q("2.04") if two else Q("1.916"))
    if not two:
        assert A * e(C) < Q("2.64")
        assert 1 - 2 * r * B > Q("0.003")
    # right edge
    low = [moment(Bl, m, j) for j in range(3)]
    high = [moment(B, m if m < 4 else 0, j) * (1 if two else e(C)) for j in range(5)]
    table = {
        2: ("2.569", "4.13", "8.27", "17", "34"),
        3: ("2.463", "4.47", "11.49", "35", "102"),
        4: ("2.499", "4.71", "13.28", "53", "220"),
    }
    h0, d1, d2, d3, d4 = map(Q, table[m])
    assert (h(B, m) if m < 4 else A) < h0
    assert low[1] > d1 and low[2] > d2
    assert high[3] < d3 and high[4] < d4
    assert high[2] < (9 if two else Q("14.71"))
    # .26 * 14.71 < 4
    assert r * high[2] < 4
    assert low[0] > Q("2.46") and moment(B, m if m < 4 else 0, 2) < 14
    assert d1 - Q("0.12") * d3 / 6 > 0
    eta = Q("0.069") if two else Q("0.081")
    assert d1 - (h0 + eta / r) / b + min(
        0, Q("0.12") * (d2 / (2 * b) - d3 / 6 - Q("0.12") * d4 / (24 * b))
    ) > Q("0.15")
    # radius bracket
    s, a = (Q("0.25"), Q("0.68")) if two else (Q("0.20"), Q("0.50"))
    assert s * (h(e(a), 2) if two else e(e(a) - 1)) + eta * s / r < a
    if m < 4:
        x, a = (Q("0.258"), Q("0.68")) if two else (Q("0.244"), Q("0.61"))
        B0 = e(a, False)
        R0 = sum((x**k + x ** (2 * k)) / k for k in range(2, 6))
        F2 = 1 + x * x + 2 * x**4
        g = R0 + x * (
            (B0**2 + F2) / 2 if two else (B0**3 + 3 * B0 * F2 + 2 * (1 + x**3)) / 6
        )

        def derivative(y):
            return x * (y**2 if two else (y**3 + y * F2) / 2)

        assert g - a > Q("0.003") and Q("0.99") < derivative(B0) < derivative(e(a)) < Q(
            "1.01"
        )
    print("case", m if m < 4 else ">=4", "OK")


for row in (2, 3, 4):
    check_row(row)

# Section 6. The error estimate holds at n=900 and decreases thereafter.
n = 900
assert (1 - Q(4, n)) ** n > Q(1, 100)
assert Q(129, 140) < Q(61, 65)
assert Q(61, 65) ** (n - 1) * n**5 < Q(1, 10**10)
assert Q(61, 65) * Q(n + 1, n) ** 5 < 1
print("All rational bounds passed.")
