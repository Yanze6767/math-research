#!/usr/bin/env python3
"""Independent affine and word checks for the near-Langford trees.

The constructor supplies the parser. Here we expand the trees forwards
and compare coefficients of gaps, without using Lean's slot deletion.
"""

from collections import Counter
from dataclasses import replace
from functools import lru_cache
from itertools import product

from construct import Leaf, construct, tables


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(factor, row):
    return tuple(factor * x for x in row)


def shift(row, k):
    c, u, v, w = row
    return c + k, u, v, w


def regions():
    # Columns are the origin and the three unit parameter directions.
    yield (2, 5, 1), (1, 2, 0), (0, 1, 0), (1, 2, 1)
    yield (1, 2, 1), (1, 2, 2), (0, 1, 0), (1, 2, 1)
    yield (1, 3, 2), (1, 2, 2), (0, 1, 0), (0, 1, 1)
    yield (1, 1, 1), (1, 2, 2), (0, 1, 1), (0, 0, 0)


def roots():
    for region, (base, u, v, w) in enumerate(regions()):
        for x, y, z in product(range(4), range(4), range(4 if region < 3 else 1)):
            b = add(base, scale(x, u), scale(y, v), scale(z, w))
            a, n, r = b
            if (n * a + n * (n - 1) // 2 - r) % 2 == 0:
                yield (region, x, y, z), (b, scale(4, u), scale(4, v), scale(4, w))


def children(frame, code):
    """Apply a partition to the columns of an entire infinite family."""
    b, *columns = frame
    idx = code % 3
    orientation = -1 if code >= 9 else 1
    u, v, w = (columns[(idx + orientation * i) % 3] for i in range(3))
    if code < 3:
        return (b, (0, 0, 0), v, w), (add(b, u), u, v, w)
    if code < 6:
        return (b, scale(2, u), v, w), (add(b, u), scale(2, u), v, w)
    return (b, u, add(u, v), w), (add(b, v), add(u, v), v, w)


def layouts(frame, node, depth=0):
    if isinstance(node, Leaf):
        yield frame, node, depth
    else:
        left, right = children(frame, node.code)
        yield from layouts(left, node.left, depth + 1)
        yield from layouts(right, node.right, depth + 1)


def affine_check(frame, plan):
    a, n, r = zip(*frame)
    require(all(x % 2 == 0 for x in n[1:] + r[1:]), "parity can change")
    p, h, sizes = plan.p, plan.h, plan.coefficients
    k = len(sizes)
    require(0 <= h <= p <= k, "bad track cuts")
    require(all(len(row) == 4 and min(row) >= 0 for row in sizes), "negative coefficient")
    labels = list(map(chr, range(65, 65 + k)))
    require(Counter(plan.word) == Counter(labels * 2), "bad layout multiplicity")
    starts = {letter: [] for letter in labels}
    pos = (0, 0, 0, 0)
    for letter in plan.word:
        starts[letter].append(pos)
        pos = add(pos, sizes[ord(letter) - 65])
    require(pos == scale(2, n), "board length")
    rho = r[0] % 2
    same = (n[0] - r[0]) % 2 == 0
    missing = add(a, r)
    last = add(a, n)
    tracks = (
        (0, h, shift(a, rho), missing),
        (h, p, shift(missing, 2), shift(last, 2 if same else 1)),
        (p, k, shift(a, 1 - rho), shift(last, 1 if same else 2)),
    )
    for low, high, expected, stop in tracks:
        for j in range(low, high):
            left, right = starts[labels[j]]
            inner = shift(add(right, scale(-1, left), scale(-1, sizes[j])), 1)
            require(inner == expected, "wrong starting distance")
            expected = add(expected, scale(2, sizes[j]))
        require(expected == stop, "wrong track length")


def check_word(a, m, b, solution, all_positions=False):
    word = solution.word()
    require(len(word) == 2 * (b - a), "word length")
    seen = {}
    for pos, d in enumerate(word, start=1):
        require(a <= d <= b and d != m, "unexpected letter")
        if d in seen:
            require(seen[d] is not None and pos - seen[d] == d, "wrong distance or multiplicity")
            seen[d] = None
        else:
            seen[d] = pos
        if all_positions:
            require(solution.at(pos) == d, "point query disagrees with word")
    require(len(seen) == b - a and all(x is None for x in seen.values()), "missing pair")


def brute(a, m, b):
    """Exact matching on the remaining positions, longest distance first."""
    ds = [d for d in range(a, b + 1) if d != m]

    @lru_cache(maxsize=None)
    def solve(mask, count):
        if not count:
            return mask == 0
        d = ds[count - 1]
        choices = mask & (mask >> d)
        while choices:
            bit = choices & -choices
            if solve(mask ^ bit ^ (bit << d), count - 1):
                return True
            choices ^= bit
        return False

    return solve((1 << (2 * len(ds))) - 1, len(ds))


def check_certificates():
    entries = tables()
    expected = dict(roots())
    require(entries.keys() == expected.keys(), "missing or extra trees")
    stats = [Counter() for _ in range(4)]
    malformed = 0
    for key, frame in expected.items():
        counts = stats[key[0]]
        counts["roots"] += 1
        for columns, leaf, depth in layouts(frame, entries[key]):
            affine_check(columns, leaf)
            counts["leaves"] += 1
            counts["depth"] = max(counts["depth"], depth)
            counts["pairs"] = max(counts["pairs"], len(leaf.coefficients))
            # A symbolic change affecting only a growth coefficient must fail.
            c, i, j, k = leaf.coefficients[0]
            damaged = replace(leaf, coefficients=((c, i, j, k + 1),) + leaf.coefficients[1:])
            try:
                affine_check(columns, damaged)
            except AssertionError:
                malformed += 1
            else:
                raise AssertionError("undetected change to a width")
            for u, v, w in ((0, 0, 0), (2, 5, 11)):
                origin, x, y, z = columns
                a, n, r = add(origin, scale(u, x), scale(v, y), scale(w, z))
                sol = construct(a, a + r, a + n)
                require(sol is not None and sol.leaf is leaf, "failed to invert a branch")
                check_word(a, a + r, a + n, sol, True)
    print("Region  Trees  Leaves  MaxDepth  MaxLabels")
    for i, counts in enumerate(stats):
        print(f'{i:6d}  {counts["roots"]:5d}  {counts["leaves"]:6d}  '
              f'{counts["depth"]:8d}  {counts["pairs"]:9d}')
    print("Total trees", len(entries))
    print("Symbolic leaves verified", sum(x["leaves"] for x in stats))
    print("Damaged leaves rejected", malformed)


def check_orders():
    matches = words = count = 0
    for n in range(1, 81):
        for a in range(1, 2 * n + 2 if n <= 9 else (n + 1) // 2 + 3):
            b = a + n
            for m in range(a, b + 1):
                count += 1
                sol = construct(a, m, b)
                if n <= 9:
                    require(brute(a, m, b) == (sol is not None), "brute force disagrees")
                    matches += 1
                if sol is not None:
                    check_word(a, m, b, sol)
                    words += 1
    print("Independent matching decisions through nine pairs", matches)
    print("Inputs through eighty pairs", count)
    print("Full words verified on these inputs", words)


def check_large():
    a, m, b = 10**100, 2 * 10**100, 3 * 10**100
    sol = construct(a, m, b)
    require(sol is not None, "missing extremal construction")
    for pos in [1, a, a + 1, m, m + 1, b, b + 1, 4 * a]:
        d = sol.at(pos)
        require(a <= d <= b and d != m, "unexpected letter at high order")
        others = [q for q in (pos - d, pos + d) if 1 <= q <= 4 * a and sol.at(q) == d]
        require(len(others) == 1, "partner query failed")
    print("Compressed queries at defect 10^100 passed")


if __name__ == "__main__":
    check_certificates()
    check_orders()
    check_large()
