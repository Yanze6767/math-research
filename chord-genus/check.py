"""Check the classification against cubic rotation systems, using annulus boundaries.

Reference: J. Burns, N. Jonoska, M. Saito (2015), Conjectures 3.2--3.4.
The input from audit.cpp gives one mate involution per dihedral orbit.
Here we verify that the orbits partition all matchings, test the proof's
constructions and compare the exact classes at the two ranges.
"""

import sys
from collections import Counter, defaultdict
from math import prod
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def normalized(word):
    ids = {}
    return tuple(ids.setdefault(c, len(ids)) for c in word)


def orbit(word):
    return {
        normalized(w[i:] + w[:i]) for w in (word, word[::-1]) for i in range(len(word))
    }


def genus(mate, inside):
    """Trace the directed boundaries of two circles joined by orientable bands."""
    succ = {}
    b = 0
    for circle in (
        sorted(inside),
        [x for x in reversed(range(len(mate))) if x not in inside],
    ):
        if not circle:
            b += 1
            continue
        succ.update(zip(circle, circle[1:] + circle[:1]))
    seen = set()
    for u in range(len(mate)):
        if u in seen:
            continue
        b += 1
        while u not in seen:
            seen.add(u)
            u = succ[mate[u]]
    top = len(mate) // 2 + 2 - b
    require(top >= 0 and top % 2 == 0, "Euler characteristic failed")
    return top // 2


def test_arcs(mate):
    """Test Lemma 4.4 of the paper or exhibit the genus-one attachment."""
    m = len(mate)
    starts = set()
    for i, j in enumerate(mate):
        if i >= j:
            continue
        first = next((x for x in range(i + 1, j) if i < mate[x] < j), None)
        second = next(
            (
                x
                for x in list(range(j + 1, m)) + list(range(i))
                if not i <= mate[x] <= j
            ),
            None,
        )
        if first is not None and second is not None:
            small = {i, j, first, mate[first], second, mate[second]}
            large = {i, j, first, second}
            require(genus(mate, large) == genus(mate, small) + 2, "Separated triple")
            return False
        starts.add(i if first is None else j)
    ends = [mate[i] for i in sorted(starts)]
    require(
        len(ends) == 1 or sum(a > b for a, b in zip(ends, ends[1:] + ends[:1])) == 1,
        "Cyclic order",
    )
    require(genus(mate, starts) == 1, "Mixed construction failed")
    return True


def expected(n):
    adjacent = tuple(x for x in range(n) for _ in range(2))
    low = {min(orbit(adjacent))}
    if n == 2:
        low.add(min(orbit((0, 1, 0, 1))))
    high = set()
    if n >= 3:
        core = (0, 1, 2) * 2
        if n == 4:
            for gap in range(4):
                high.add(min(orbit((3,) + core[:gap] + (3,) + core[gap:])))
        else:
            high.add(min(orbit(core + adjacent[6:])))
    return low, high


def analyze(path):
    seen = defaultdict(set)
    sizes = Counter()
    classes = defaultdict(lambda: defaultdict(set))
    mixed = Counter()
    for line in path.read_text().splitlines():
        encoded, raw = line.split()
        mate = tuple(ord(b) - ord("A") for b in encoded)
        m = len(mate)
        n = m // 2
        require(
            1 <= n <= 7
            and 2 * n == m
            and all(0 <= j < m and i != j and mate[j] == i for i, j in enumerate(mate)),
            "Bad pairing",
        )
        gens = tuple(int(c) for c in raw)
        require(gens == tuple(range(min(gens), max(gens) + 1)), "Unexpected gap")
        word = tuple(min(i, j) for i, j in enumerate(mate))
        eq = orbit(word)
        rep = min(eq)
        require(rep not in seen[n], "Duplicate class")
        seen[n].add(rep)
        sizes[n] += len(eq)
        classes[n][raw].add(rep)
        if test_arcs(mate):
            require(1 in gens, "Missing genus-one attachment")
            mixed[n] += 1
        else:
            require(len(gens) >= 3, "Missing third genus")
        if len(gens) == 2:
            require(raw in ("01", "12"), "Unexpected two-value range")

    print("n  matchings  orbits  assignments  no-123321  [0,1]  [1,2]")
    total = 0
    for n in range(1, 8):
        require(sizes[n] == prod(range(1, 2 * n, 2)), "Incomplete coverage")
        low, high = expected(n)
        require(classes[n]["01"] == low, "Unexpected [0,1] class")
        require(classes[n]["12"] == high, "Unexpected [1,2] class")
        tests = len(seen[n]) * 4**n
        total += tests
        print(
            f"{n} {sizes[n]:10} {len(seen[n]):7} {tests:12} {mixed[n]:10} {len(low):6} {len(high):6}"
        )
    print(f"Total representatives: {sum(map(len, seen.values()))}")
    print(f"Total attachment choices on representatives: {total}")
    print("All mixed constructions, separated triples and two-value classes agree.")


if __name__ == "__main__":
    analyze(Path(sys.argv[1]))
