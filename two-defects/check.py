"""Verify the two-defect construction from the output words.

A separate search for small orders does not assume any parity restriction
or use the table. The main loop tests every applicable row, including ties.
"""

from itertools import combinations

from construct import RULES, choices, construct, expand


def verify(n, a, b, word):
    if word is None or len(word) != 2 * (n - 2):
        raise AssertionError((n, a, b, "missing or wrong length"))
    positions = [[] for _ in range(n + 1)]
    for i, x in enumerate(word):
        if not 1 <= x <= n:
            raise AssertionError((n, a, b, "bad letter", x))
        positions[x].append(i)
    for d in range(1, n + 1):
        p = positions[d]
        if d in (a, b):
            if p:
                raise AssertionError((n, a, b, "omitted letter present", d))
        elif len(p) != 2 or p[1] - p[0] != d:
            raise AssertionError((n, a, b, d, p))


def search(n, a, b):
    """Branch on the label with the fewest possible pairs."""
    def solve(unused, labels):
        if not labels:
            return not unused
        options, d = min(((unused & (unused >> k), k) for k in labels),
                         key=lambda t: bin(t[0]).count("1"))
        while options:
            one = options & -options
            if solve(unused ^ one ^ (one << d), labels - {d}):
                return True
            options ^= one
        return False

    return solve((1 << (2 * n - 4)) - 1, set(range(1, n + 1)) - {a, b})


def main():
    counts = dict(searches=0, small=0, large=0, rows=0, parity=0, sum=0)
    hits = set()
    for n in range(2, 90):
        for a, b in combinations(range(1, n + 1), 2):
            word = construct(n, a, b)
            if n <= 11:
                counts["searches"] += 1
                if search(n, a, b) != (word is not None):
                    raise AssertionError((n, a, b, "search mismatch"))

            # Direct parity and distance-sum obstructions.
            count = n - 2
            total = n * (n + 1) // 2 - a - b
            if (total - count) % 2 or total > count ** 2:
                if word is not None:
                    raise AssertionError((n, a, b, "unexpected solution"))
                counts["parity" if (total - count) % 2 else "sum"] += 1
                continue

            verify(n, a, b, word)
            if n < 8:
                counts["small"] += 1
                continue
            counts["large"] += 1
            for rule, k in choices(n, b, a):
                verify(n, a, b, expand(n, b, a, rule, k))
                hits.add(rule.number)
                counts["rows"] += 1

    ids = [row.number for group in RULES.values() for row in group]
    if ids != list(range(1, 91)) or hits != set(ids) or len(RULES) != 30:
        raise AssertionError("table coverage")
    print("Independent existence searches, n = 2..11:", counts["searches"])
    print("All unordered omissions, n = 2..89")
    print("  rejected by parity:", counts["parity"])
    print("  additional rejections by distance sum:", counts["sum"])
    print("  words verified for n < 8:", counts["small"])
    print("  words verified for n >= 8:", counts["large"])
    print("  row applications verified, including alternatives:", counts["rows"])
    print("  distinct rows and categories used:", len(hits), len(RULES))
    cases = [(100000, 1, 3), (100001, 50001, 99999),
             (100002, 50001, 49998), (100003, 99999, 100000)]
    for n, a, b in cases:
        verify(n, a, b, construct(n, b, a))
    print("Large orders checked:", *(n for n, _, _ in cases))


if __name__ == "__main__":
    main()
