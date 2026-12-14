"""Verify the finite signed skeleton counts in the double occurrence word note.

Signs 0,+1,-1 stand for singleton, forward, reverse. Only the standard
library is used. All words are normalized in first-occurrence order.
"""

import sys
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb


def require(test, *detail):
    if not test:
        raise ArithmeticError(detail)


def normalize(w, signs):
    order = dict.fromkeys(w)
    codes = dict(zip(order, range(len(order))))
    return tuple(codes[x] for x in w), tuple(signs[x] for x in order)


def matchings(n):
    """Pair the first position with any other position and recurse."""
    if not n:
        yield ()
        return
    for w in matchings(n - 1):
        tail = tuple(i + 1 for i in w)
        for j in range(len(tail) + 1):
            yield (0,) + tail[:j] + (0,) + tail[j:]


@lru_cache(maxsize=50000)
def links(w):
    """Potential joins. Each is (left label, right label, orientation)."""
    first = {}
    second = {}
    for i, x in enumerate(w):
        (second if x in first else first)[x] = i
    edges = []
    for x, i in first.items():
        y = w[i + 1]
        if first[y] != i + 1:
            continue
        d = second[y] - second[x]
        if abs(d) == 1:
            edges.append((x, y, d))
    return tuple(edges)


def maximal(w, signs):
    return not any(signs[x] in (0, d) and signs[y] in (0, d) for x, y, d in links(w))


def one_step(w, signs, removed):
    """Is the remainder a single repeat or return pattern?"""
    rest = tuple(x for x in w if x != removed)
    k = len(rest) // 2
    if not k or len(set(rest[:k])) != k:
        return False
    for d in (1, -1):
        if rest[:k][::d] == rest[k:] and all(signs[x] in (0, d) for x in rest[:k]):
            return True
    return False


def all_two():
    raw = 0
    found = set()
    rows = {}
    for k in range(2, 5):
        for word in matchings(k):
            census = [0] * (k + 1)
            for tags in product((0, 1, -1), repeat=k):
                raw += 1
                if not maximal(word, tags):
                    continue
                if any(one_step(word, tags, j) for j in range(k)):
                    found.add((word, tags))
                    census[tags.count(1) + tags.count(-1)] += 1
            if sum(census):
                rows[word] = census
    print("Oriented skeletons tested for index two:", raw)
    for w in sorted(rows, key=lambda w: (len(w), w)):
        print(" ", "".join(str(x + 1) for x in w), *rows[w])
    return found


def pieces(sign, count):
    """All ways to split a component into count positive-length components."""
    if count == 1:
        yield (sign,)
    elif sign:
        yield from product((0, sign), repeat=count)


@lru_cache(maxsize=None)
def cuts(k):
    """At most two internal cuts, counted in either copy of each block."""
    return tuple(x for x in product(range(3), repeat=k) if sum(x) <= 2)


def refinements(w, signs):
    k = len(signs)
    for cut in cuts(k):
        first = []
        second = []
        length = 0
        for i, c in enumerate(cut):
            segment = tuple(range(length, length + c + 1))
            length += c + 1
            first.append(segment)
            second.append(segment[::-1] if signs[i] == -1 else segment)
        seen = set()
        raw = []
        for x in w:
            raw.extend((second if x in seen else first)[x])
            seen.add(x)
        for tags in product(*(pieces(s, c + 1) for s, c in zip(signs, cut))):
            yield tuple(raw), sum(tags, ())


def all_three(two):
    """Invert one maximal deletion from every index-two skeleton.

    A new block can split the old components at most twice. The refinement
    enumerates these cuts first, then rejects every nonmaximal result.
    Deleting the new block recovers an index-two word by construction.
    """
    refined = set()
    for w, s in two:
        refined.update(refinements(w, s))
    found = set()
    for w, s in refined:
        n = len(s)
        new = (n,)
        for i in range(len(w) + 1):
            for j in range(i, len(w) + 1):
                candidate = w[:i] + new + w[i:j] + new + w[j:]
                for tag in (0, 1, -1):
                    full = s + (tag,)
                    if maximal(candidate, full):
                        pair = normalize(candidate, full)
                        if pair not in two:
                            found.add(pair)
    return found


def table(skeletons, minimum, maximum):
    counts = Counter((len(s), len(s) - s.count(0)) for _, s in skeletons)
    require(all(minimum <= k <= maximum for k, _ in counts), "component range")
    for k in range(minimum, maximum + 1):
        print(" ", k, *[counts[k, j] for j in range(k + 1)])
    return counts


def fillings(n, k, r):
    if r == 0:
        return int(n == k)
    if n < k + r:
        return 0
    return comb(n - k - 1, r - 1)


def total(matrix, n):
    return sum(c * fillings(n, k, r) for (k, r), c in matrix.items())


def main(path):
    two = all_two()
    print("Index two. Rows give k then counts by number of long components.")
    c2 = table(two, 2, 4)
    require(len(two) == 275, "index two", len(two))
    three = all_three(two)
    print("Index three. Rows give k then counts by number of long components.")
    c3 = table(three, 3, 7)
    print("Signed skeletons at index three:", len(three))
    print("n, index-two count, index-three count")
    with open(path, "w", encoding="ascii") as f:
        for n in range(1, 15):
            a, b = total(c2, n), total(c3, n)
            if n >= 3:
                require(3 * a == 7 * n**3 - 18 * n**2 - 7 * n + 30, n, a)
            print(n, a, b)
            print(n, a, b, file=f)
    row = [total(c3, n) for n in range(8, 15)]
    coeff = []
    while row:
        coeff.append(row[0])
        row = [y - x for x, y in zip(row, row[1:])]
    print("Newton coefficients at n=8 for index three:", *coeff)


if __name__ == "__main__":
    main(sys.argv[1])
