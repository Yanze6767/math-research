#!/usr/bin/env python3
"""Construct a near-Langford word on [a,b] with m omitted.

The only input data are the trees in the Lean sources. Indices at the
command line are one-based. A block is described by its size and the
first position of each occurrence.
"""

from __future__ import annotations

import argparse
import re
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Dict, Iterator, Optional, Tuple, Union

TABLES = Path(__file__).resolve().parents[1] / "formal" / "MathResearch" / "Langford"
ROW = re.compile(
    r'theorem row(\d{4}) : Required \(start (\d) (\d) (\d) (\d)\) := by\s+'
    r'intro _\s+apply verified \(strips% "([^"]+)"\)\s+decide \+kernel'
)
Key = Tuple[int, int, int, int]
Width = Tuple[int, int, int, int]


@dataclass(frozen=True)
class Leaf:
    p: int
    h: int
    word: str
    coefficients: Tuple[Width, ...]


@dataclass(frozen=True)
class Branch:
    code: int
    left: Tree
    right: Tree


Tree = Union[Leaf, Branch]


def read_tree(lines: Iterator[str]) -> Tree:
    fields = next(lines).split()
    if len(fields) == 1:
        code = int(fields[0])
        if not 0 <= code < 12:
            raise ValueError("Unknown branch code")
        return Branch(code, read_tree(lines), read_tree(lines))
    p, h, word, *items = fields
    rows = tuple(tuple(map(int, item.split(","))) for item in items)
    if not rows or any(len(row) != 4 or min(row) < 0 for row in rows):
        raise ValueError("Expected four nonnegative coefficients per label")
    return Leaf(int(p), int(h), word, rows)


@lru_cache(maxsize=1)
def tables() -> Dict[Key, Tree]:
    result = {}
    for path in sorted(TABLES.glob("Cases*.lean")):
        source = path.read_text(encoding="utf-8")
        entries = ROW.findall(source)
        if not entries or len(entries) != source.count("theorem row"):
            raise ValueError(f"Unreadable table in {path.name}")
        for name, s, x, y, z, body in entries:
            key = tuple(map(int, (s, x, y, z)))
            if name != s + x + y + z or key in result:
                raise ValueError(f"Invalid or duplicate row {name}")
            lines = iter(body.strip().splitlines())
            result[key] = read_tree(lines)
            if next(lines, None) is not None:
                raise ValueError(f"Trailing data in row {name}")
    return result


def locate(a: int, n: int, r: int) -> Tuple[Key, Tuple[int, int, int]]:
    """Invert the four parameterizations and separate the residues."""
    if r == 0:
        a, r = a + 1, n
    if r == n:
        s, x, y, z = 3, a - 1, n + 1 - 2 * a, 0
    elif r < a:
        s, x, y, z = 0, a - r - 1, n - 2 * a - 1, r - 1
    elif r < 2 * a:
        s, x, y, z = 1, r - a, n - 2 * a, 2 * a - r - 1
    else:
        s, x, y, z = 2, a - 1, n - r - 1, r - 2 * a
    if min(x, y, z) < 0:
        raise ArithmeticError("Negative parameter")
    return (s, x % 4, y % 4, z % 4), (x // 4, y // 4, z // 4)


def descend(tree: Tree, u: int, v: int, w: int) -> Tuple[Leaf, Tuple[int, int, int]]:
    """Each branch first reorders the coordinates, then takes one of two cases."""
    while isinstance(tree, Branch):
        q = tree.code
        if q % 3 == 1:
            u, v, w = v, w, u
        elif q % 3 == 2:
            u, v, w = w, u, v
        if q >= 9:
            v, w = w, v
        if q < 3:
            right = u > 0
            if right:
                u -= 1
        elif q < 6:
            right = u % 2 == 1
            u //= 2
        else:
            right = u < v
            if right:
                v -= u + 1
            else:
                u -= v
        tree = tree.right if right else tree.left
    return tree, (u, v, w)


@dataclass(frozen=True)
class Block:
    label: str
    width: int
    left: int
    right: int

    @property
    def first(self) -> int:
        return self.right - self.left - self.width + 1

    def value(self, position: int) -> Optional[int]:
        """Read one letter without expanding the word."""
        if self.left <= position < self.left + self.width:
            return self.first + 2 * (self.left + self.width - 1 - position)
        if self.right <= position < self.right + self.width:
            return self.first + 2 * (position - self.right)
        return None


@dataclass(frozen=True)
class Construction:
    n: int
    key: Key
    params: Tuple[int, int, int]
    leaf: Leaf
    blocks: Tuple[Block, ...]

    def at(self, position: int) -> int:
        if not 1 <= position <= 2 * self.n:
            raise ValueError("The position must be in [1, 2(b-a)]")
        for block in self.blocks:
            letter = block.value(position)
            if letter is not None:
                return letter
        raise ArithmeticError("Position was left empty")

    def word(self) -> Tuple[int, ...]:
        letters = [0] * (2 * self.n)
        for block in self.blocks:
            for j in range(block.width):
                d = block.first + 2 * j
                letters[block.left + block.width - 2 - j] = d
                letters[block.right - 1 + j] = d
        return tuple(letters)


def obstruction(a: int, m: int, b: int) -> Optional[str]:
    if a < 1 or a >= b or not a <= m <= b:
        raise ValueError("Expected 1 <= a <= m <= b and a < b")
    n = b - a
    total = (a + b) * (n + 1) // 2 - m
    if (total - n) % 2:
        return "the distance sum and the number of pairs have opposite parity"
    if total > n * n:
        return "the distance sum exceeds the square of the number of pairs"
    return None


def construct(a: int, m: int, b: int) -> Optional[Construction]:
    """Return the compressed word, or None if the mathematical tests fail."""
    if obstruction(a, m, b):
        return None
    n = b - a
    key, args = locate(a, n, m - a)
    leaf, (u, v, w) = descend(tables()[key], *args)
    widths = [c + i * u + j * v + k * w for c, i, j, k in leaf.coefficients]
    starts = [[] for _ in widths]
    pos = 1
    for label in leaf.word:
        i = ord(label) - ord("A")
        starts[i].append(pos)
        pos += widths[i]
    if pos != 2 * n + 1:
        raise ArithmeticError("The blocks do not cover the board")
    blocks = tuple(Block(chr(65 + i), width, *starts[i])
                   for i, width in enumerate(widths))
    return Construction(n, key, (u, v, w), leaf, blocks)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, help="lower endpoint of the distance interval")
    parser.add_argument("m", type=int, help="distance to omit")
    parser.add_argument("b", type=int, help="upper endpoint of the distance interval")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--blocks", action="store_true", help="show the compressed representation")
    group.add_argument("--at", type=int, metavar="POSITION", help="read just one position")
    args = parser.parse_args()
    try:
        solution = construct(args.a, args.m, args.b)
        if solution is None:
            print("No solution because", obstruction(args.a, args.m, args.b))
        elif args.at is not None:
            print(solution.at(args.at))
        elif args.blocks:
            print("Row", "".join(map(str, solution.key)))
            print("Free parameters", *solution.params)
            print("Layout", solution.leaf.word)
            print("Track cuts", solution.leaf.h, solution.leaf.p)
            print("Label Width Left Right LeastDistance")
            for block in solution.blocks:
                if block.width:
                    print(block.label, block.width, block.left, block.right, block.first)
        else:
            print("Word", *solution.word())
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
