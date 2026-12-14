"""Exact checks for the binomial gcd note. Python 3.8+, standard library only."""

from itertools import product
from math import comb, gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O.")


def is_prime(v):
    return v > 1 and all(v % d for d in range(2, isqrt(v) + 1))


def is_prime_power(v):
    """Include primes themselves. The first nontrivial divisor must be prime."""
    for d in range(2, isqrt(v) + 1):
        if v % d == 0:
            while v % d == 0:
                v //= d
            return v == 1
    return v >= 2


def no_borrow_indices(n):
    """Enumerate k with k-1 digitwise below n-1 in base 3, excluding 3 | k."""
    digits = []
    v = n - 1
    while v:
        v, digit = divmod(v, 3)
        digits.append(range(digit + 1))
    for terms in product(*digits):
        k = 1 + sum(d * 3**i for i, d in enumerate(terms))
        if k % 3:
            yield k


def factorial_valuation(n, q):
    """Legendre's formula, for q prime."""
    result = 0
    while n:
        n //= q
        result += n
    return result


def check_counterexample():
    n = 3**21 + 3**6 + 3
    p = n - 62
    assert n == 10460353935 == 3 * 5 * 43 * 16217603
    assert all(is_prime(q) for q in (3, 5, 43, 16217603, p))
    assert all(not is_prime_power(v) for v in range(p + 1, n + 1))
    print("n, p, b(n) =", n, p, n - p)

    # These congruences persist for exponents shifted by 84j.
    assert pow(3, 6, 5) == 4 and pow(3, 21, 5) == 3
    assert pow(3, 6, 43) == 41 and pow(3, 21, 43) == 42
    assert all(pow(3, 84, q) == 1 for q in (5, 43))

    candidates = list(no_borrow_indices(n))
    assert len(candidates) == 8
    for k in candidates:
        assert not (n - p < k < p and gcd(n, k) == 1)
        print("no borrow k, gcd(k,n) =", k, gcd(n, k))

    # Cross-check the witness valuations by two independent calculations.
    witnesses = [(3, 244, 2), (5, 127, 1), (43, 64, 1), (16217603, 64, 1), (p, 64, 1)]
    result = 1
    for q, k, target in witnesses:
        assert n - p < k < p and gcd(n, k) == 1
        a = comb(n, k)
        assert a % q**target == 0 and a % q ** (target + 1) != 0
        v = (
            factorial_valuation(n, q)
            - factorial_valuation(k, q)
            - factorial_valuation(n - k, q)
        )
        assert v == target
        result *= q**v
        print("q, witness k, valuation =", q, k, v)
    assert result == 3 * n * p == 328257011390784120765
    print("Predicted, actual (using the proof for all other primes) =", n * p, result)


def check_even_examples():
    for u in (3, 5, 7):
        n = 5 * 2**u + 2
        largest = next(x for x in range(n, 1, -1) if is_prime_power(x))
        result = 0
        for k in range(n - largest + 1, largest):
            if gcd(k, n) == 1:
                result = gcd(result, comb(n, k))
        assert result % 8 == 4
        print("even n, largest prime power, gcd =", n, largest, result)


if __name__ == "__main__":
    check_counterexample()
    check_even_examples()
