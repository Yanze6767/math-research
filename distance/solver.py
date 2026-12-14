"""Exact distance and shortest paths for Nabergall's gapped repeat (2017, §2.2).

One edge inserts or removes two equal nonempty blocks at arbitrary positions.
A str is a word of Unicode code points. A term is a tuple of one-character
strings (constants) and integers (variable names). No bound on inserted
block lengths is supplied or assumed. The search can be very expensive.

The word-equation rules follow Nielsen transformation, as in Lin and
Majumdar (2021), §3.1, applied to entire systems. See proof.pdf.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from typing import Dict, Tuple, Union

Token = Union[str, int]
Term = Tuple[Token, ...]
System = Tuple[Tuple[Term, Term], ...]
Solution = Dict[int, str]


def _normal(system: System) -> System | None:
    """Cancel common ends, discard identities and detect local conflicts."""
    out = []
    for left, right in system:
        while left and right and left[0] == right[0]:
            left, right = left[1:], right[1:]
        while left and right and left[-1] == right[-1]:
            left, right = left[:-1], right[:-1]
        if not left and not right:
            continue
        if not left or not right:
            if any(isinstance(t, str) for t in left + right):
                return None
        elif any(
            isinstance(left[j], str) and isinstance(right[j], str) for j in (0, -1)
        ):
            return None
        out.append((left, right))
    return tuple(out)


def _choices(system: System):
    """Each branch replaces x by the empty term or by t x."""
    left, right = min(system, key=lambda pair: len(pair[0]) + len(pair[1]))
    for first, other in ((left, right), (right, left)):
        if not first or isinstance(first[0], str):
            continue
        x = first[0]
        yield x, ()
        if other:
            yield x, (other[0], x)


def _replace(term: Term, x: int, replacement: Term) -> Term:
    return tuple(t for v in term for t in (replacement if v == x else (v,)))


def _eval(term: Term, values: Solution) -> str:
    return "".join(t if isinstance(t, str) else values.get(t, "") for t in term)


def solve(system: System) -> Solution | None:
    """Return one satisfying assignment or None. Unassigned variables are empty."""
    counts = Counter(
        t for eq in system for side in eq for t in side if isinstance(t, int)
    )
    if any(n > 2 for n in counts.values()):
        raise ValueError("each variable may occur at most twice in the entire system")
    start = _normal(system)
    if start is None:
        return None
    parent = {start: None}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        if not state:
            values = {}
            while parent[state] is not None:
                state, x, repl = parent[state]
                values[x] = _eval(repl, values)
            assert all(_eval(lh, values) == _eval(rh, values) for lh, rh in system)
            return values
        for x, repl in _choices(state):
            nxt = _normal(
                tuple(
                    (_replace(lh, x, repl), _replace(rh, x, repl)) for lh, rh in state
                )
            )
            if nxt is not None and nxt not in parent:
                parent[nxt] = (state, x, repl)
                queue.append(nxt)
    return None


def _trial(u: str, v: str, steps: int, insertions: int) -> tuple[str, ...] | None:
    """Order insertions before deletions by merging their gaps at each valley."""
    equations = []
    last = tuple(u)
    outputs = []
    for i in range(steps):
        a, x, b, c = range(4 * i, 4 * i + 4)
        small, large = (a, b, c), (a, x, b, x, c)
        before, after = (small, large) if i < insertions else (large, small)
        equations.append((last, before))
        last = after
        outputs.append(last)
    equations.append((last, tuple(v)))
    values = solve(tuple(equations))
    if values is None:
        return None
    words = [u]
    for output in outputs:
        w = _eval(output, values)
        if w != words[-1]:  # Remove identity moves (empty block).
            words.append(w)
    return tuple(words)


def _connected(u: str, v: str) -> bool:
    return all(k % 2 == 0 for k in Counter(u + v).values())


def within(u: str, v: str, k: int) -> tuple[str, ...] | None:
    """Find a path with at most k steps or establish that none exists."""
    if k < 0 or not _connected(u, v):
        return None
    if u == v:
        return (u,)
    k = min(k, 1 + (len(u) + len(v)) // 2)
    # Pure deletion cannot increase length, pure insertion cannot decrease it.
    for j in range(int(len(u) <= len(v)), k + 1 - int(len(u) >= len(v))):
        path = _trial(u, v, k, j)
        if path is not None:
            return path
    return None


def shortest(u: str, v: str) -> tuple[str, ...] | None:
    """Return a shortest path, or None if the endpoints are disconnected."""
    if not _connected(u, v):
        return None
    for k in range(2 + (len(u) + len(v)) // 2):
        path = within(u, v, k)
        if path is not None:
            return path
    raise AssertionError("the parity construction guarantees a path")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Exact gapped-repeat distance")
    parser.add_argument("u")
    parser.add_argument("v")
    args = parser.parse_args()
    result = shortest(args.u, args.v)
    if result is None:
        print("distance = infinity")
    else:
        print("distance =", len(result) - 1)
        print(" -> ".join(map(repr, result)))
