"""Finite audits of the repeat solver and of the prime incidence construction."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import gcd

from solver import shortest, solve, within


def binary(limit):
    for length in range(limit + 1):
        for letters in product("ab", repeat=length):
            yield "".join(letters)


def deletions(w):
    """Try the two starting positions and the common length directly."""
    for i in range(len(w)):
        for j in range(i + 1, len(w)):
            for h in range(1, min(j - i, len(w) - j) + 1):
                if w[i : i + h] == w[j : j + h]:
                    yield w[:i] + w[i + h : j] + w[j + h :]


def validate(path, u, v):
    assert path[0] == u and path[-1] == v
    for before, after in zip(path, path[1:]):
        short, long = sorted((before, after), key=len)
        assert short in deletions(long)


def small_examples():
    # Endpoints have length <= 4. Intermediate words provide upper bounds only.
    # Lower bounds come from parity, inequality, and exhaustive one-step tests.
    edges = defaultdict(set)
    for w in binary(10):
        for y in deletions(w):
            edges[w].add(y)
            edges[y].add(w)
    counts = Counter()
    for u, v in combinations_with_replacement(binary(4), 2):
        p = shortest(u, v)
        q = shortest(v, u)
        if any(k % 2 for k in Counter(u + v).values()):
            assert p is q is None
            counts[None] += 1
            continue
        if u == v:
            exact = 0
        elif v in edges[u]:
            exact = 1
        else:
            assert edges[u] & edges[v]
            exact = 2
        for path, a, b in ((p, u, v), (q, v, u)):
            assert len(path) == exact + 1
            validate(path, a, b)
        counts[exact] += 1
    print("Binary endpoints through length four, unordered with repetition")
    for i in (0, 1, 2, None):
        print("distance", i if i is not None else "infinity", counts[i])
    print("Validated both directions for", sum(counts.values()), "pairs.")


def regressions():
    # Variables are integers. Include cyclic states, unsatisfiable systems,
    # forced empty values, and constraints propagating between equations.
    assert solve(((("a", 0), (0, "b")),)) is None
    assert solve((((0, 1), (1, 0)),)) is not None
    assert solve((((0, 1), ()), ((0,), ("a",)))) is None
    assert solve((((0, 1), ("a", "b")), ((1, 0), ("b", "a")))) == {0: "a", 1: "b"}
    assert solve((((0, 1), ("a", "b")), ((1, 0), ("a", "a")))) is None
    try:
        solve((((0, 0), (0,)),))
    except ValueError:
        pass
    else:
        raise AssertionError("nonquadratic input was accepted")
    assert within("ab", "ba", 1) is None
    assert within("", "", -1) is None
    for u, v, d in (
        ("ab", "ba", 2),
        ("abcabd", "cd", 1),
        ("abc", "cba", 2),
        ("aabbcc", "", 3),
    ):
        p = shortest(u, v)
        validate(p, u, v)
        assert len(p) == d + 1
        print(" -> ".join(map(repr, p)))
    validate(within("abcabd", "cd", 3), "abcabd", "cd")


def prime_incidence(n=64):
    # This checks gcd identities only. No finite experiment tests undecidability.
    primes = []
    j = 5
    while len(primes) < 3 * n:
        if all(j % d for d in range(2, j)):
            primes.append(j)
        j += 2
    alpha, beta, p = primes[::3], primes[1::3], primes[2::3]
    e = [s - t for s in range(n) for t in range(s + 1)][:n]
    a, b = [], []
    prod_a = prod_b = 1
    for i in range(n):
        a.append(2 * p[e[i]] * beta[i] * prod_a)
        b.append(3 * p[e[i]] * alpha[i] * prod_b)
        prod_a *= alpha[i]
        prod_b *= beta[i]
    assert gcd(gcd(a[0], a[1]), b[0]) == 1
    for i, j in product(range(n), repeat=2):
        assert gcd(a[i], a[j]) % 2 == gcd(b[i], b[j]) % 3 == 0
        g = gcd(a[i], b[j])
        if i == j:
            assert g == p[e[i]]
        else:
            assert g % (beta[i] if i < j else alpha[j]) == 0
        assert all((q % g == 0) == (i == j and k == e[i]) for k, q in enumerate(p))
    print("Prime construction:", n * n, "mixed gcds against", n, "target primes each.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    small_examples()
    regressions()
    prime_incidence()
