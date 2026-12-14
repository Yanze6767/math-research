"""Check the local port calculation in the equal-frequency construction."""

from itertools import permutations, product


def require(condition):
    if not condition:
        raise ValueError("unexpected port permutation or boundary count")


def cycle(ports, reverse=False):
    step = -1 if reverse else 1
    return {x: ports[(i + step) % len(ports)] for i, x in enumerate(ports)}


def trace(rotations, bands):
    """Follow oriented boundary strands, retaining each exposed port."""
    other = {}
    for a, b in bands:
        require(a in rotations and b in rotations)
        require(a != b and a not in other and b not in other)
        other[a], other[b] = b, a
    free = rotations.keys() - other.keys()
    unseen = set(rotations)
    ends = {}
    for a in free:
        x = a
        while True:
            unseen.remove(x)
            y = rotations[x]
            if y in free:
                ends[a] = y
                break
            x = other[y]
    require(set(ends.values()) == free)
    loops = 0
    while unseen:
        start = x = next(iter(unseen))
        loops += 1
        while True:
            unseen.remove(x)
            x = other[rotations[x]]
            if x == start:
                break
    return ends, loops


def module(s, t):
    rotations = cycle("bucv", s)
    rotations.update(cycle("EwzF", t))
    return rotations, [("u", "z"), ("v", "w")]


def main():
    table = ("EbF", "EFc", "EcF", "EFb")
    for s, t in product(range(2), repeat=2):
        target = cycle(table[2 * s + t])
        fixed = "b" if s != t else "c"
        target[fixed] = fixed
        require(trace(*module(s, t)) == (target, 0))
    print("Two-vertex module: all four signed rotations verified.")
    possible = [cycle(("A",) + p) for p in permutations("DEF")]
    for p in permutations("BCD"):
        outcomes = {}
        for s, t in product(range(2), repeat=2):
            rot, bands = module(s, t)
            rot.update(cycle(("A",) + p))
            bands.extend([("B", "b"), ("C", "c")])
            ports, loops = trace(rot, bands)
            require(ports in possible and loops == 0)
            closed, b = trace(rot, bands + [("A", "F"), ("D", "E")])
            require(not closed)
            outcomes[s, t] = b
        for (s, t), first in outcomes.items():
            require({first, outcomes[1 - s, 1 - t]} == {1, 3})
    print("Six input cycles, four choices each: 24 transfers, 12 paired closures.")
    for t in range(2):
        # Incoming and outgoing ports at visits one and two are (I,x) and (y,O).
        ports, loops = trace(cycle("IyxO", t), [("x", "y")])
        require(ports == cycle("IO") and loops == 1)
    print("Adjacent pair: both rotations preserve the strand and add one boundary.")


if __name__ == "__main__":
    main()
