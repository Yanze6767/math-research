"""Check the crossing-graph proof of the first failure of Arredondo's Conjecture 1.

The search retains all sets inducing disjoint unions of cliques. For each one
we allow arbitrary disjoint contiguous blocks per round, dropping maximality.
Projecting any true reduction gives such a schedule on its round-deleted letters.
Hence this proves a lower bound. The C++ audit separately applies the exact rules.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def restrict(word, letters):
    return "".join(c for c in word if c in letters)


def partitions_into_rounds(w):
    """Yield remainders after deleting any disjoint family of blocks, even none."""
    if not w:
        yield ""
        return
    for v in partitions_into_rounds(w[1:]):
        yield w[0] + v
    for h in range(1, len(w) // 2 + 1):
        u = w[:h]
        if len(set(u)) == h and w[h : 2 * h] in (u, u[::-1]):
            yield from partitions_into_rounds(w[2 * h :])


@lru_cache(None)
def relaxed_depth(word):
    if not word:
        return 0
    return 1 + min(
        (relaxed_depth(v) for v in set(partitions_into_rounds(word)) if v != word),
        default=100,
    )


def crossing_edges(word):
    """Match the endpoints directly by reading restricted two-letter words."""
    alphabet = "".join(sorted(set(word)))
    graph = {x: set() for x in alphabet}
    for x, y in combinations(alphabet, 2):
        if restrict(word, {x, y}) in (x + y + x + y, y + x + y + x):
            graph[x].add(y)
            graph[y].add(x)
    return graph


def is_cluster(vertices, graph):
    # A simple graph is a union of cliques iff all open neighborhoods are cliques.
    return all(
        y in graph[x]
        for v in vertices
        for x, y in combinations(graph[v].intersection(vertices), 2)
    )


def clusters(graph):
    """Prune at the first induced three-vertex path, a hereditary obstruction."""
    letters = sorted(graph)

    def visit(selected, start):
        yield selected
        for i in range(start, len(letters)):
            next_set = selected + letters[i]
            if is_cluster(next_set, graph):
                yield from visit(next_set, i + 1)

    yield from visit("", 0)


def verify(word, expected):
    graph = crossing_edges(word)
    n = len(graph)
    require(Counter(word) == {x: 2 for x in graph}, "Invalid multiplicities")
    require(word in (ROOT / "proof.tex").read_text(), "Witness missing from manuscript")
    records = {}
    for letters in clusters(graph):
        records[letters] = relaxed_depth(restrict(word, letters))
    freq = Counter(map(len, records))
    depth = {
        size: min(depth for x, depth in records.items() if len(x) == size)
        for size in sorted(freq)
    }
    saving = max(k - d for k, d in depth.items())
    require(n - saving == expected, "Failure of projected lower bound")
    # Keep a single return of the desired size (or a repeat for W5).
    keep = {5: "AB", 11: "ABC", 20: "ABCD"}[n]
    require(
        relaxed_depth(restrict(word, keep)) == 1 and len(keep) == saving + 1,
        "Upper bound failed",
    )
    print(f"Size {n}: {len(records)} cluster sets including the empty set")
    print("  Counts by size:", *(freq[i] for i in depth))
    print("  Minimum projected rounds:", *depth.values())
    print(f"  Index from projection and final block: {expected}")
    if n == 20:
        firsts = {a + b + c + "RST" for a in "CD" for b in "GI" for c in "MN"}
        require({x for x in records if len(x) >= 6} == firsts, "Wrong six-letter cases")
        for s in sorted(firsts):
            renaming = str.maketrans(s, "CGMRST")
            require(
                restrict(word, s).translate(renaming) == "CGMCGRSTSTRM", "Wrong order"
            )
        check_large_table(graph, records)
    if n == 11:
        require(
            {restrict(word, s) for s in records if len(s) >= 5}
            == {"ADEFIFIEAD", "ABCFCFBKAK", "DGHIJIJHDG"},
            "Wrong five-letter cases",
        )
        check_small_table(graph, records)


def subsets(s):
    for i in range(len(s) + 1):
        for t in combinations(s, i):
            yield "".join(t)


def parts(graph, x):
    later = {y for y in graph if y > x}
    return later - graph[x], later & graph[x]


def available(graph, U, Y):
    return "".join(sorted(y for y in U if not graph[y].intersection(Y)))


def check_large_table(graph, records):
    groups = {
        "A": "EFOP HJQS MNRT",
        "C": "EFGI HJKL MNOP",
        "E": "HJQ MNRT",
        "G": "HJKL MNOP Q",
        "H": "MNRT",
        "K": "MNOP QS RT",
        "M": "",
        "O": "QS RT",
    }
    masks = {
        "A": "EF:GIKL H:IKL J:KL MNOP: Q:CD RST:CDGI",
        "C": "EF:S GI:RST HJ:QS KLOP: MN:QRST",
        "E": "H:IKLOPS J:KLOPS MN:OPS Q:S R:GIS T:GI",
        "G": "H:IS JQ:S KLOP: MN:RST",
        "H": "MN:OPQS R:IS T:I",
    }
    # For each size of Y the displayed sets cover all possible U_Y.
    bounds = {
        "A": [("BCDGIKL", 4), ("GIKL CDGI", 2), ("IKL CDGI", 2), ("I", 1)],
        "C": [("DQRST", 4), ("QRST", 3), ("QS RST", 3), ("S", 1)],
        "E": [("FGIKLOPS", 4), ("GIS IKLOPS", 3), ("IS OPS", 2)],
        "G": [("IRST", 4), ("IS RST", 3), ("S", 1), ("", 0)],
        "H": [("IJKLOPQS", 4), ("IS OPQS", 2)],
        "K": [("L", 1), ("", 0), ("", 0), ("", 0)],
        "M": [("NOPQRST", 4)],
        "O": [("P", 1), ("", 0), ("", 0)],
    }
    for a, b in ("AB", "CD", "EF", "GI", "HJ", "KL", "MN", "OP"):
        require(
            all((v in graph[a]) == (v in graph[b]) for v in graph if v > b),
            "Row reduction failed",
        )
    for x, colouring in groups.items():
        U, V = parts(graph, x)
        require(
            sorted(colouring.replace(" ", "")) == sorted(V), "Incorrect neighborhood"
        )
        for group in colouring.split():
            require(
                all(v not in graph[u] for u, v in combinations(group, 2)),
                "Improper coloring",
            )
        if x in masks:
            listed = {
                y: ys
                for part in masks[x].split()
                for xs, ys in [part.split(":")]
                for y in xs
            }
            require(
                listed == {y: available(graph, U, y) for y in V},
                "Wrong singleton entry",
            )
        require("".join(sorted(U)) == bounds[x][0][0], "Incorrect nonneighbors")
        for row, bound in bounds[x]:
            for t in row.split(" "):
                require(
                    max(len(v) for v in subsets(t) if v in records) <= bound,
                    "Invalid cluster bound",
                )
        for Y in subsets(sorted(V)):
            if all(v in graph[u] for u, v in combinations(Y, 2)):
                allowed = set(available(graph, U, Y))
                row, _ = bounds[x][len(Y)]
                require(
                    any(allowed <= set(t) for t in row.split(" ")),
                    "Missing intersection",
                )
    print("  All large-table entries and all eight maximum sets verified.")


def check_small_table(graph, records):
    entries = {
        "A": "BCEFI DGHJK EFI/I/I/C/BCF",
        "B": "CFK DEGHIJ F/F/K///C",
        "C": "JK DEFGHI J//K/JK/J/",
        "D": "EFHIJ GK HIJ/F",
        "E": "FI GHJK I/I//F",
        "F": "K GHIJ K///",
        "G": "HIJK  ",
    }
    for x, line in entries.items():
        U, V = parts(graph, x)
        actual = " ".join(
            (
                "".join(sorted(U)),
                "".join(sorted(V)),
                "/".join(available(graph, U, y) for y in sorted(V)),
            )
        )
        require(actual == line, "Incorrect small table")
        require(
            max(len(t) for t in subsets(sorted(U)) if t in records) <= 3,
            "Too many nonneighbors",
        )
        for Y in subsets(sorted(V)):
            if len(Y) >= 2 and all(v in graph[u] for u, v in combinations(Y, 2)):
                require(
                    len(Y) == 2 and len(available(graph, U, Y)) <= 1,
                    "Unexpected clique",
                )
    print("  All small-table entries and all three maximum sets verified.")


def main():
    lines = (ROOT / "witnesses.txt").read_text().splitlines()
    require(len(lines) == 3, "Expected three test words")
    for line in lines:
        word, cost = line.split()
        verify(word, int(cost))


if __name__ == "__main__":
    main()
