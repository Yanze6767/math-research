#!/usr/bin/env python3
"""Edge profiles of rigid double occurrence words, with optional exact counts.

Conventions follow Arredondo (2014), Definition 4.9. The paired-vector
factorization is from Wang (2026, v2.0), Theorem 6.1. We shift the rows
at the marked gap, keep the root separate and track both restricted ranks.
See proof.pdf for the classification and the fixed-rank running time.
"""

import argparse
from collections import Counter, OrderedDict, defaultdict
from functools import lru_cache
import sys


def paired(word):
    """Return indexed visits and their ordered endpoints. Relabel in visit order."""
    index, visits, left, right = {}, [], [], []
    for k, label in enumerate(word):
        if label not in index:
            index[label] = len(left)
            left.append(k)
            right.append(None)
        else:
            i = index[label]
            if right[i] is not None:
                raise ValueError("A label occurs more than twice")
            right[i] = k
        visits.append(index[label])
    if not left or None in right:
        raise ValueError("A nonempty word with two occurrences of each label is required")
    return visits, left, right


def parity(n):
    return n.bit_count() & 1 if hasattr(int, "bit_count") else bin(n).count("1") & 1


def dual(v, even):
    """Swap each adjacent pair of coordinates. They form symplectic pairs."""
    return ((v & even) << 1) | ((v >> 1) & even)


def mismatch(visits, left, c, even):
    """Find a wrong entry of the current Gram matrix without building it.

    Open intervals of each type are held in order of left endpoint.
    At a closing endpoint, every still-open interval either contains it
    or crosses it. At an opening endpoint, completed intervals are disjoint.
    """
    active, completed = {}, {}
    for k, i in enumerate(visits):
        code, covector = c[i], dual(c[i], even)
        if left[i] == k:
            for t, j in completed.items():
                if parity(covector & t):
                    return i, j
            active.setdefault(code, OrderedDict())[i] = None
        else:
            del active[code][i]
            for t, group in active.items():
                if not group:
                    continue
                if parity(covector & t):
                    j = next(iter(group))
                    if left[j] < left[i]:
                        return i, j
                else:
                    j = next(reversed(group))
                    if left[j] > left[i]:
                        return i, j
            completed[code] = i
    return None


def factor(visits, left, right):
    """Factor the interlacement matrix as C J C^T, pivoting two bits at a time."""
    c = [0] * len(left)
    rank = even = 0
    while True:
        pivot = mismatch(visits, left, c, even)
        if pivot is None:
            return c, rank, even
        u, v = pivot
        cu, cv = dual(c[u], even), dual(c[v], even)

        def residual(i, j, covector):
            cross = (left[i] < left[j] < right[i]) ^ (left[i] < right[j] < right[i])
            return cross ^ parity(c[i] & covector)

        c = [
            a | (residual(i, u, cu) << rank) | (residual(i, v, cv) << (rank + 1))
            for i, a in enumerate(c)
        ]
        even |= 1 << rank
        rank += 2


def lift(visits, left, c, rank):
    """Low bits hold the first half of a row. High bits hold the second."""
    prefix = 0
    base = [0] * len(left)
    for k, i in enumerate(visits):
        if left[i] == k:
            prefix ^= c[i]
            base[i] = prefix
        else:
            base[i] ^= prefix
            base[i] |= c[i] << rank
    return prefix, base


def pair_type(v, delta):
    w = v ^ delta
    return (v, w) if v <= w else (w, v)


def update(types, key, delta):
    types[key] += delta
    if not types[key]:
        del types[key]


def extend(basis, v):
    """Canonical reduced binary basis with strictly decreasing leading bits."""
    for row in basis:
        v = min(v, v ^ row)
    if v == 0:
        return basis
    rows = [min(row, row ^ v) for row in basis]
    rows.append(v)
    return tuple(sorted(rows, reverse=True))


def gram_rank(basis, rank, even):
    """Rank of Wang's block form [[0,J],[J,J]] on the indicated subspace."""
    reduced = ()
    low = (1 << rank) - 1
    for v in basis:
        a, b = v & low, v >> rank
        f = dual(b, even) | (dual(a ^ b, even) << rank)
        row = sum(parity(f & y) << j for j, y in enumerate(basis))
        reduced = extend(reduced, row)
    return len(reduced)


def spans(types, counts):
    """Compute span weights, or just support. Equal pairs are grouped."""
    states = {(): 1}
    for (a, b), copies in types.items():
        more = defaultdict(int)
        for basis, weight in states.items():
            x, y = extend(basis, a), extend(basis, b)
            if counts:
                more[x] += weight
                more[y] += weight
                if copies > 1:
                    more[extend(x, b)] += weight * ((1 << copies) - 2)
            else:
                more[x] = more[y] = 1
                if copies > 1:
                    more[extend(x, b)] = 1
        states = more
    return states


class Analysis:
    """All gaps are numbered before the indicated zero-based visit."""

    def __init__(self, word):
        self.visits, self.left, self.right = paired(word)
        self.c, self.rank, self.even = factor(self.visits, self.left, self.right)
        self.root, self.base = lift(self.visits, self.left, self.c, self.rank)

    def witnesses(self, k):
        """A bit tuple in order of first appearance for each attainable pair at k."""
        if not 0 <= k < len(self.visits):
            raise ValueError("The marked gap is outside the word")
        states = {(): None}
        for i, v in enumerate(self.base):
            if self.left[i] < k <= self.right[i]:
                v ^= self.root
            after = {}
            for basis, path in states.items():
                for bit in (0, 1):
                    row = v ^ self.c[i] if bit else v
                    after.setdefault(extend(basis, row), (bit, path))
            states = after
        out = {}
        for basis, path in states.items():
            d = gram_rank(basis, self.rank, self.even) // 2
            g = gram_rank(extend(basis, self.root), self.rank, self.even) // 2
            if (g, d < g) not in out:
                bits = []
                while path is not None:
                    bit, path = path
                    bits.append(bit)
                out[g, d < g] = tuple(reversed(bits))
        return out

    def profiles(self, counts=False):
        """Yield (gap, {(genus, unifacial): multiplicity or 1}) in cyclic order."""
        t = self.root
        types = Counter(pair_type(v, c) for v, c in zip(self.base, self.c))
        current = list(self.base)

        @lru_cache(maxsize=4096)
        def height(basis):
            r = gram_rank(basis, self.rank, self.even)
            if r % 2:
                raise ArithmeticError("An alternating rank was odd")
            return r // 2

        @lru_cache(maxsize=512)
        def solve(key):
            out = Counter()
            for basis, weight in spans(dict(key), counts).items():
                d, g = height(basis), height(extend(basis, t))
                if g - d not in (0, 1):
                    raise ArithmeticError("Unexpected rank change")
                if counts:
                    out[g, d < g] += weight
                else:
                    out[g, d < g] = 1
            return tuple(sorted(out.items()))

        for k, i in enumerate(self.visits):
            key = tuple(sorted((ab, f if counts else min(f, 2)) for ab, f in types.items()))
            yield k, dict(solve(key))
            # Moving over visit i toggles just its row pair by the root vector.
            update(types, pair_type(current[i], self.c[i]), -1)
            current[i] ^= t
            update(types, pair_type(current[i], self.c[i]), 1)


def tests(profile):
    """Two answers for this one edge, in the order of the thesis."""
    lo, hi = min(profile)[0], max(profile)[0]
    lower = not any(u for _, u in profile) or (lo, True) in profile
    return lower, (hi, False) in profile


def run(argv=None):
    parser = argparse.ArgumentParser(description="Classify the two edge properties of a rigid word.")
    parser.add_argument("word", nargs="?", help="one character per label")
    parser.add_argument("--labels", action="store_true", help="read whitespace-separated labels from stdin")
    parser.add_argument("--counts", action="store_true", help="compute exact rotation counts")
    parser.add_argument("--summary", action="store_true", help="print only graph-level results")
    parser.add_argument("--witness", type=int, metavar="K", help="also give a rotation for each type at gap K")
    opt = parser.parse_args(argv)
    if opt.labels == (opt.word is not None):
        parser.error("Supply one word or use --labels")
    try:
        analysis = Analysis(sys.stdin.read().split() if opt.labels else opt.word)
    except ValueError as e:
        parser.error(str(e))
    if opt.witness is not None and not 0 <= opt.witness < len(analysis.visits):
        parser.error("The marked gap is outside the word")
    print("Vertices:", len(analysis.left))
    print("Interlacement rank:", analysis.rank)
    if not opt.summary:
        print("Gap before visit | minimum | maximum | genus (one boundary, two boundaries)")
        if not opt.counts:
            print("A plus means attainable. A dot means absent.")
    failures = [0, 0]
    for k, profile in analysis.profiles(opt.counts):
        flags = tests(profile)
        for j in (0, 1):
            failures[j] += not flags[j]
        if not opt.summary:
            def mark(g, u):
                x = profile.get((g, u), 0)
                return str(x) if opt.counts else ("+" if x else ".")
            entries = "  ".join(
                f"{g} ({mark(g, True)}, {mark(g, False)})" for g in sorted({g for g, _ in profile})
            )
            yes = ["yes" if b else "no" for b in flags]
            print(f"{k:16} | {yes[0]:7} | {yes[1]:7} | {entries}")
    for title, bad in zip(("Minimum", "Maximum"), failures):
        print(f"{title} property: {'no' if bad else 'yes'} ({bad} failing edges)")
    if opt.witness is not None:
        print(f"Gap {opt.witness} witnesses in order of first appearance (1 reverses the rotation):")
        for (g, single), bits in sorted(analysis.witnesses(opt.witness).items()):
            kind = "one boundary" if single else "two boundaries"
            print(f"Genus {g}, {kind}:", "".join(map(str, bits)))


if __name__ == "__main__":
    run()
