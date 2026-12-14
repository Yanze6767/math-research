"""Construct a perfect Skolem-type word omitting two distances.

The 90 fixed rules in rules.txt are the tables in proof.pdf. Each gives
a constant-size description. Expanding it writes two positions per label.
"""

import argparse
from pathlib import Path
from typing import NamedTuple


SMALL = {
    (2, 1, 2): "",
    (3, 2, 3): "11",
    (4, 2, 4): "3113",
    (5, 1, 5): "423243",
    (5, 2, 4): "531135",
    (5, 3, 5): "411242",
    (6, 1, 4): "63523265",
    (6, 1, 6): "52423543",
    (6, 2, 3): "64511465",
    (6, 2, 5): "64113463",
    (6, 3, 4): "62521165",
    (6, 3, 6): "51142524",
    (6, 4, 5): "63113262",
    (6, 5, 6): "42324311",
    (7, 1, 2): "7463543765",
    (7, 1, 4): "7526235736",
    (7, 1, 6): "7425243753",
    (7, 2, 3): "7561145764",
    (7, 2, 5): "7461143763",
    (7, 2, 7): "6115346354",
    (7, 3, 4): "7262511765",
    (7, 3, 6): "7115242754",
    (7, 4, 5): "7262113763",
    (7, 4, 7): "6352326511",
    (7, 5, 6): "7423243711",
    (7, 6, 7): "5242354311",
}
EXCEPTIONS = {(3, 1, 2), (4, 1, 3), (5, 1, 3), (6, 1, 2)}
TAGS = "123OEABC"


class Rule(NamedTuple):
    number: int
    tag: str
    test: str
    offset: int
    gate: str
    odd: str
    even: str
    links: tuple


def read_rules():
    rules = {}
    for line in Path(__file__).with_name("rules.txt").read_text("ascii").splitlines():
        if line.startswith("#"):
            continue
        i, tag, test, c, gate, odd, even, *pairs = line.split()
        links = tuple(tuple(pair.split("/")) for pair in pairs)
        rule = Rule(int(i), tag, test, int(c), gate, odd, even, links)
        rules.setdefault(tag, []).append(rule)
    return rules


RULES = read_rules()


def category(n, d):
    if d <= 3:
        return str(d)
    if d >= n - 2:
        return "ABC"[d - (n - 2)]
    return "O" if d % 2 else "E"


def choices(n, a, b):
    """Applicable (rule, bridge length) pairs for an admissible n >= 8."""
    r = n // 2 - 3
    s = n - 6 - r
    x, y = category(n, a), category(n, b)
    if TAGS.index(x) > TAGS.index(y):
        x, y, a, b = y, x, b, a
    t = s if (x in "ABC") != (y in "ABC") else r
    for rule in RULES[x + y]:
        k = t + rule.offset
        if k < 4 or k > n - 3 or k in (a, b):
            continue
        values = dict(T=t, a=a, b=b, m=min(a, b), u=min(a, k), v=min(b, k))
        if rule.test == "*" or all(
            values[z] % int(mod) == int(res)
            for z, mod, _, res in rule.test.split(",")
        ):
            yield rule, k


def strip(origin, width, height, tip, excluded):
    """Yield absolute pairs from one strip, possibly skipping two ranks."""
    p = width - 1
    cuts = sorted((d - p) // 2 for d in excluded
                  if p + 2 <= d <= p + 2 * height and (d - p) % 2 == 0)
    moves = []
    if tip != ".":
        f, e, y = map(int, tip.split(","))
        if len(cuts) != 1 + bool(f) or -cuts[0] % abs(e) != y:
            raise ValueError("inconsistent replacement data")
        if f:
            moves.append((cuts[1], f))
        moves.append((cuts[0], e))
    elif cuts:
        raise ValueError("unhandled omission")

    for rank in range(1, height + 1):
        lo, hi = origin - rank, origin + p + rank
        for cut, step in moves:
            if rank == cut:
                if step > 0:
                    hi = lo + step
                else:
                    lo = hi + step
                break
            if rank < cut and (cut - rank) % abs(step) == 0:
                lo += step
                hi += step
        yield lo, hi


def expand(n, a, b, rule, k):
    """Convert a row and its bridge length into a list indexed from zero."""
    r = n // 2 - 3
    s = n - 6 - r
    wide = int(rule.gate == "W")
    alpha = r + int(rule.gate == "L")
    beta = 2 * r + s + 5 - int(rule.gate == "R") - wide
    extra = {"L": 0, "G": 2 * r + 4, "W": 2 * r + 4, "R": 2 * n - 5}

    def site(name):
        if name == "X":
            return extra[rule.gate]
        return {"O": alpha, "E": beta}[name[0]] + int(name[1:])

    word = [0] * (2 * n - 4)

    def put(i, j):
        if not (0 <= i < j < len(word)) or word[i] or word[j]:
            raise ValueError(f"bad pair {i}, {j} in row {rule.number}")
        word[i] = word[j] = j - i

    for i, j in strip(alpha, 4, r, rule.odd, (a, b, k)):
        put(i, j)
    for i, j in strip(beta, 3 + 2 * wide, s - wide, rule.even, (a, b, k)):
        put(i, j)
    for x, y in rule.links:
        put(site(x), site(y))
    return word


def construct(n, a, b):
    """Return a word, or None if no word exists. Either order is accepted."""
    a, b = sorted((a, b))
    if not 1 <= a < b <= n:
        raise ValueError("the two omitted distances must be distinct and in [1, n]")
    if (a + b - n // 2) % 2 or (n, a, b) in EXCEPTIONS:
        return None
    if n <= 7:
        return list(map(int, SMALL[n, a, b]))
    rule, k = next(choices(n, a, b))
    return expand(n, a, b, rule, k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="largest distance before omissions")
    parser.add_argument("a", type=int, help="first omitted distance")
    parser.add_argument("b", type=int, help="second omitted distance")
    args = parser.parse_args()
    n, a, b = args.n, args.a, args.b
    try:
        word = construct(n, a, b)
    except ValueError as exc:
        parser.error(str(exc))
    if word is None:
        reason = "parity" if (a + b - n // 2) % 2 else "distance sum"
        print(f"No solution ({reason}).")
        return
    if n >= 8:
        rule, k = next(choices(n, a, b))
        print(f"Row {rule.number:02d} ({rule.tag}), bridge {k}")
    print("Word:", *word)


if __name__ == "__main__":
    main()
