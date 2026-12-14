"""Audit arbitrary marked edges by tracing the two darts of each edge.

No matrix formula is used for the boundary-walk oracle. Dart indexing
follows Wang (2026, v2.0), Section 2. Positions are numbered from zero.
"""

from collections import Counter
from itertools import product
from random import Random

from analyze import Analysis, dual, parity, tests


def check(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def matchings(n):
    """All words up to renaming, with both the start and direction fixed."""
    w = [-1] * (2 * n)

    def visit(label):
        if label == n:
            yield tuple(w)
            return
        i = w.index(-1)
        w[i] = label
        for j in range(i + 1, len(w)):
            if w[j] == -1:
                w[j] = label
                yield from visit(label + 1)
                w[j] = -1
        w[i] = -1

    yield from visit(0)


def walk(w, assigned=None):
    """Count genus and edge type for every rotation by literal face cycles."""
    m = len(w)
    n = m // 2
    rot = {}
    for i, x in enumerate(w):
        if x in rot:
            j = rot[x]
            rot[x] = ((2 * j - 1) % (2 * m), 2 * i - 1, 2 * j, 2 * i)
        else:
            rot[x] = i
    result = [Counter() for _ in w]
    rotations = product((1, -1), repeat=n) if assigned is None else [tuple(1 - 2 * b for b in assigned)]
    for bits in rotations:
        nxt = [None] * (2 * m)
        for row, step in zip(rot.values(), bits):
            for i, arc in enumerate(row):
                nxt[arc ^ 1] = row[(i + step) % 4]
        b, cycle = 0, [0] * (2 * m)
        for start in range(2 * m):
            if cycle[start]:
                continue
            b += 1
            i = start
            while not cycle[i]:
                cycle[i] = b
                i = nxt[i]
            check(i == start, "Boundary was not a cycle")
        check(b <= n + 2 and (n + 2 - b) % 2 == 0, w, b)
        genus = (n + 2 - b) // 2
        for k, row in enumerate(result):
            row[genus, cycle[2 * k - 2] == cycle[2 * k - 1]] += 1
    return result


def check_factor(a):
    """Check every entry and compute the full interlacement rank separately."""
    pivot = {}
    for i, c in enumerate(a.c):
        l, r = a.left[i], a.right[i]
        row = 0
        for j, d in enumerate(a.c):
            link = (l < a.left[j] < r) ^ (l < a.right[j] < r)
            check(link == parity(dual(c, a.even) & d), "Wrong Gram entry", i, j)
            row |= link << j
        while row:
            low = row & -row
            if low in pivot:
                row ^= pivot[low]
            else:
                pivot[low] = row
                break
    check(len(pivot) == a.rank, "Wrong crossing rank")


def crossing_rows(w):
    """Recount crossings directly, independently of the lift."""
    pos = {}
    for k, label in enumerate(w):
        pos.setdefault(label, []).append(k)
    return {
        x: {y for y, (a, b) in pos.items() if (l < a < r) != (l < b < r)}
        for x, (l, r) in pos.items()
    }


def pieces(w):
    """Split at isolated letters. A step may have an empty side."""
    if not w:
        return
    rows = crossing_rows(w)
    for x, links in rows.items():
        if not links:
            i, j = w.index(x), len(w) - 1 - w[::-1].index(x)
            yield from pieces(w[i + 1:j])
            yield from pieces(w[j + 1:] + w[:i])
            return
    yield rows


def structural(w, a, direct, lower, upper):
    lo = min(direct[0])[0]
    hi = max(direct[0])[0]
    rows = crossing_rows(w)
    degrees = [len(links) for links in rows.values() if links]
    even = all(d % 2 == 0 for d in degrees)
    star = len(degrees) >= 3 and sorted(degrees) == [1] * (len(degrees) - 1) + [len(degrees) - 1]
    any_one = any(one for row in direct for _, one in row)
    check(any_one != even, "Odd-degree test", w)
    if lo <= 1:
        clique_test = all(
            all(len(t) % 2 == 0 for t in graph.values())
            or all(len(t) == len(graph) - 1 for t in graph.values())
            for graph in pieces(w)
        )
        check(lower == clique_test, "Minimum classification", w)
    if hi <= 2:
        check(upper != star, "Maximum classification", w)
    if a.rank <= 2:
        check(lower == (even or len(degrees) == 2), "Rank-two minimum", w)
        check(upper != star, "Rank-two maximum", w)


def verify(w, witnesses=False):
    a = Analysis(w)
    check_factor(a)
    direct = walk(w)
    lower, upper = True, True
    for k, row in a.profiles(True):
        check(row == direct[k], "Counts", w, k, row, direct[k])
    for k, row in a.profiles(False):
        check(row == dict.fromkeys(direct[k], 1), "Support", w, k)
        if witnesses:
            certs = a.witnesses(k)
            check(set(certs) == set(row), "Missing witness", w, k)
            for cell, bits in certs.items():
                check(walk(w, bits)[k] == {cell: 1}, "Invalid rotation", w, k, bits, cell)
        lo, hi = tests(row)
        lower &= lo
        upper &= hi
    structural(w, a, direct, lower, upper)
    return lower, upper


def exhaustive():
    total = masks = edges = 0
    print("order   words   yes/yes   yes/no   no/yes   no/no")
    for n in range(1, 7):
        groups = Counter(verify(w, n <= 4) for w in matchings(n))
        count = sum(groups.values())
        check(count == (1, 3, 15, 105, 945, 10395)[n - 1], n, count)
        total += count
        masks += count << n
        edges += 2 * n * count
        print(n, count, *(groups[key] for key in product((True, False), repeat=2)), sep="   ", flush=True)
    print(f"Checked {total} words, {masks} rotations and {edges} marked edges.")
    print("All applicable parity, small-genus and rank-two classifications agree.")


def samples():
    rng = Random(58939)
    for n in range(7, 11):
        w = list(range(n)) * 2
        for _ in range(4):
            rng.shuffle(w)
            verify(w, True)
    print("Checked 16 further words at orders 7 through 10 with fixed seed 58939.")
    for w in ("ABAB", "ABACBC", "ABACBDCD", "ABACBDECDE"):
        a = Analysis(w)
        bad = [[], []]
        for k, row in a.profiles(True):
            for j, ok in enumerate(tests(row)):
                if not ok:
                    bad[j].append(k)
        print(f"{w} failing minimum edges {bad[0]}, failing maximum edges {bad[1]}.")
        result = verify(w, True)
        for k in range(len(w)):
            padded = w[:k] + "XX" + w[k:]
            check(verify(padded) == result, "Loop padding", w, k)
    print("Witness masks agree with dart cycles through order 4 and on all 20 selected words.")


def repeated():
    # Arredondo (2014), Theorem 4.2. Repeats have high crossing rank.
    for n in range(2, 11):
        a = Analysis(list(range(n)) * 2)
        if n % 2:
            target = {(0, False): 2, (1, False): (1 << n) - 2}
        else:
            target = {(1, True): 2, (1, False): (1 << n) - 2}
        for k, row in a.profiles(True):
            check(row == target, "Repeat", n, k, row)
    # The star formula in the note refines Wang's unmarked counts on p. 20.
    for n in (50, 51, 2000, 2001):
        a = Analysis(list(range(n)) + [0] + list(range(n - 1, 0, -1)))
        for k, row in a.profiles(True):
            if k in (0, 1, n, n + 1):
                target = {(1, False): 2, (1, True): 2, (2, True): (1 << n) - 4}
            else:
                target = {(1, False): 4, (2, True): 4, (2, False): (1 << n) - 8}
            check(row == target, "Star", n, k)
    n = 5000
    w = [0, 1, 0, 1] + [j for j in range(2, n) for _ in range(2)]
    a = Analysis(w)
    for k, row in a.profiles(True):
        expected = {(1, False): 1 << n} if k > 4 and k % 2 else {
            (1, True): 1 << (n - 1), (1, False): 1 << (n - 1)
        }
        check(row == expected, "Adjacent pairs", k)
    print("Checked repeats at orders 2 to 10 and stars at orders 50, 51, 2000 and 2001.")
    print("Checked 10000 edges with 5000 vertices and interlacement rank 2.")


if __name__ == "__main__":
    exhaustive()
    samples()
    repeated()
