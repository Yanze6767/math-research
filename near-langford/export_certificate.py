#!/usr/bin/env python3
"""Export the verified Lean data as a portable plain-text PDF supplement."""

from pathlib import Path
import sys

from construct import ROW, TABLES, read_tree, tables


def export():
    """Keep each tree in the same preorder and coefficient notation as Lean."""
    trees = tables()
    header = [
        "# Near-Langford sequences of arbitrary defect",
        "# Project initiated by Yanze Liu, 14 December 2026",
        "# OpenAI Codex developed the search programs and Lean formalization.",
        "# https://github.com/Yanze6767/math-research/blob/f888508ef9a3658e0af373d86cd75bec9f00eeb0/AUTHORSHIP.md",
        "# https://github.com/Yanze6767/math-research",
        "#",
        "# Classification data for pp. 4-6 of the paper.",
        "# Ignore blank lines and lines beginning with #.",
        "# row sxyz gives the region s and residues x,y,z.",
        "# Read a tree in preorder. A single digit or integer q (0-11)",
        "# denotes a split, followed by its left and right subtrees.",
        "# Other lines give p, h, the layout, then one coefficient tuple",
        "# per label in alphabetical order, with c,i,j,k denoting",
        "# c + i*u + j*v + k*w. See p. 6 for the split substitutions.",
        "#",
    ]
    license_file = Path(__file__).resolve().parents[1] / "LICENSES" / "MIT.txt"
    header.extend(("# " + s).rstrip() for s in license_file.read_text(encoding="utf-8").splitlines())
    blocks = {}
    for path in sorted(TABLES.glob("Cases*.lean")):
        for name, *_, body in ROW.findall(path.read_text(encoding="utf-8")):
            key = tuple(map(int, name))
            lines = [line.strip() for line in body.splitlines() if line.strip()]
            source = iter(lines)
            if read_tree(source) != trees[key] or next(source, None) is not None:
                raise ValueError(f"Mismatch in row {name}")
            if key in blocks:
                raise ValueError(f"Duplicate row {name}")
            blocks[key] = "\n".join([f"row {name}", *lines])
    if blocks.keys() != trees.keys() or not blocks:
        raise ValueError("The export does not cover the verified rows")
    return "\n\n".join(["\n".join(header), *(blocks[key] for key in sorted(blocks))]) + "\n"


if __name__ == "__main__":
    sys.stdout.buffer.write(export().encode("ascii"))
