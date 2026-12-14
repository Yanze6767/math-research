"""Exact coverage proof for 1 <= t <= 3**105. Uses Python 3.8+ only.

Every external row is an untrusted hint. Verify it before any pruning.
The analytic power saving in the accompanying note does not use this file.
"""

import sys
from collections import Counter
from contextlib import nullcontext
from itertools import combinations
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O.")

L = 105
LIMIT = 3**L
PLACE = [3**j for j in range(L)]
ALL_FIRST = sum(1 << (2 * j) for j in range(L))


def check_pattern(positions, exponent):
    """Check a subword m and certify gcd(k, 2^(6t)+2) = 1 for every t."""
    assert positions and positions == sorted(positions)
    assert 0 <= positions[0] <= positions[-1] < L
    counts = Counter(positions)
    assert max(counts.values()) <= 2
    m = sum(PLACE[j] for j in positions)
    k = 9 * m + (2 if m % 2 else 1)
    assert k % 2 == 1 and 2 < k < 9 * LIMIT
    assert exponent > 0 and pow(2, exponent, k) == 1
    for p in 2, 3:
        while exponent % p == 0:
            exponent //= p
    assert gcd(pow(2, exponent, k) + 1, k) == 1
    # A ternary digit is encoded by an initial segment of two tokens.
    return tuple(2 * j + d for j in sorted(counts) for d in range(counts[j]))


def load_patterns():
    # Map each pattern with its last token removed to the set of banned continuations.
    rules = {}
    count = 0
    with Path(__file__).with_name("patterns.txt").open(encoding="ascii") as fh:
        for line in fh:
            word, e = line.split()
            rule = check_pattern([int(j) for j in word.split(",")], int(e))
            prefix = rule[:-1]
            bit = 1 << rule[-1]
            old = rules.get(prefix, 0)
            assert not old & bit
            rules[prefix] = old | bit
            count += 1
    print("Certified universal patterns:", count, flush=True)
    return rules


def survivors(rules):
    """Generate each ternary word containing no certified subword exactly once."""
    max_size = max(map(len, rules))

    def visit(prefix, value, banned):
        yield value
        if not prefix:
            possible = ALL_FIRST
        else:
            last = prefix[-1]
            # Start a new digit farther up, or increase the current one from 1 to 2.
            possible = ALL_FIRST & ~((1 << (last + 1)) - 1)
            if last % 2 == 0:
                possible |= 1 << (last + 1)
        possible &= ~banned
        while possible:
            bit = possible & -possible
            possible -= bit
            j = bit.bit_length() - 1
            # Only new subwords containing j can introduce further exclusions.
            updated = banned
            for length in range(min(len(prefix) + 1, max_size)):
                for subset in combinations(prefix, length):
                    updated |= rules.get(subset + (j,), 0)
            yield from visit(prefix + (j,), value + PLACE[j // 2], updated)

    yield from visit((), 0, rules.get((), 0))


def log_tables():
    """Lift t in blocks of seven ternary digits, since 64 generates 1+9Z mod 9*3^L."""
    width = 3**7
    assert L % 7 == 0
    modulus = 9 * LIMIT
    tables = []
    for start in range(0, L, 7):
        unit = 3**start
        base = pow(64, unit, modulus)
        inverse = pow(base, -1, modulus)
        table = [None] * width
        u = v = 1
        for i in range(width):
            assert (u - 1) % (9 * unit) == 0
            key = (u - 1) // (9 * unit) % width
            assert table[key] is None
            table[key] = (i * unit, v)
            u = u * base % modulus
            v = v * inverse % modulus
        assert all(row is not None for row in table)
        tables.append((9 * unit, table))
    return tables


def exponent_for(word, tables):
    # At each stage x is 64 raised to the still unknown part of the exponent.
    x = 9 * word + 1
    t = 0
    for base, table in tables:
        step, inv = table[(x - 1) // base % len(table)]
        t += step
        x = x * inv % (9 * LIMIT)
    assert x == 1
    return t if t else LIMIT


def individual(t, word, expanded=False):
    """Try one nonzero digit at a time, then pairs. Check actual coprimality."""
    # Include extra digits to handle the all-zero low word, e.g. t = 3**L.
    width = L + 64
    if expanded:
        word = (pow(64, t, 9 * 3**width) - 1) // 9
    units = []
    j = 0
    while word:
        word, d = divmod(word, 3)
        if d:
            k = 2 + 9 * 3**j
            if k.bit_length() <= 6 * t and gcd(k, pow(2, 6 * t, k) + 2) == 1:
                return k
            units.extend([3**j] * d)
        j += 1
    for a, b in combinations(units, 2):
        k = 1 + 9 * (a + b)
        if k.bit_length() <= 6 * t and gcd(k, pow(2, 6 * t, k) + 2) == 1:
            return k
    if not expanded:
        return individual(t, 0, True)
    raise AssertionError(f"No single/pair witness for t={t}")


def main(out):
    rules = load_patterns()
    tables = log_tables()
    # Universal witnesses are inside the open band for t > L.
    assert 9 * LIMIT < 2 ** (6 * (L + 1))
    for t in range(1, L + 1):
        k = individual(t, (pow(64, t, 9 * LIMIT) - 1) // 9)
        if out:
            print(-1, t, k, file=out)
    n = 0
    largest = 0
    for word in survivors(rules):
        t = exponent_for(word, tables)
        assert 1 <= t <= LIMIT
        # Direct modular check independent of the lifting steps.
        assert pow(64, t, 9 * LIMIT) == 9 * word + 1
        k = individual(t, word)
        if out:
            print(word, t, k, file=out)
        largest = max(largest, k)
        n += 1
    print("Low words checked individually:", n)
    print("Largest individual witness:", largest)
    print("Covered every positive t through", LIMIT)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: check.py [temporary-witness-file]")
    file = (
        open(sys.argv[1], "w", encoding="ascii") if len(sys.argv) > 1 else nullcontext()
    )
    with file as out:
        main(out)
