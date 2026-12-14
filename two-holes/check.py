"""Run the independent checks for prescribed holes, optionally regenerating all hints."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import lzma
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
BUILD = HERE.parent / "build"
SLABS = range(48)
HINTS = HERE / "hints.xz"


def program(name):
    return str(BUILD / ("holes-" + name))


def invoke(name, *args, data=None, reject=False):
    result = subprocess.run([program(name), *map(str, args)], input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE if reject else None, check=not reject)
    if reject and result.returncode != 1:
        raise ValueError(f"{name} did not reject an invalid input as expected")
    return result.stdout


def load_hints():
    """The archive contains 48 plain text sections, one decimal integer per call."""
    with lzma.open(HINTS) as f:
        pieces = f.read().split(b"Slab ")
    if pieces[0] or len(pieces) != 49:
        raise ValueError("unexpected hint file")
    parts = {}
    for i, part in enumerate(pieces[1:]):
        first, body = part.split(b"\n", 1)
        if first != str(i).encode() or not body:
            raise ValueError("missing hint section")
        parts[i] = body
    return parts


def save_hints(sources, dst):
    """Regenerate a local copy. The checked-in file is never overwritten."""
    with lzma.open(dst, "wb", preset=6) as stream:
        for i in SLABS:
            data = (sources / f"{i}.dat").read_bytes()
            if not data.endswith(b"\n"):
                raise ValueError("incomplete recording")
            stream.write(f"Slab {i}\n".encode() + data)


def check_printer():
    for n, m, p, q in [(1, 1, 1, 2), (7, 1, 5, 7), (99, 97, 1, 197),
                       (100, 6, 15, 39), (119, 1, 24, 60), (122, 1, 24, 60),
                       (128, 127, 133, 212), (100000, 6, 25003, 37723)]:
        raw = invoke("construct", n, m, p, q).decode().split()
        if raw[0] != "Word:" or len(raw) != 2*n+1:
            raise ValueError(f"word expected at order {n}")
        occurrences = {}
        for i, d in enumerate(map(int, raw[1:]), 1):
            occurrences.setdefault(d, []).append(i)
        if occurrences.pop(0) != [p, q] or set(occurrences) != set(range(1, n+1)) - {m}:
            raise ValueError("incorrect holes or labels")
        for d, (a, b) in occurrences.items():
            if b-a != d:
                raise ValueError("wrong distance")
    for args in [(2, 2, 2, 3), (6, 4, 6, 7), (100, 6, 15, 38)]:
        if invoke("construct", *args) != b"No solution\n":
            raise ValueError("negative test failed")
    invoke("construct", 10, 2, 4, 4, reject=True)
    print("Printer checks passed through a word of 200000 positions")


def check_rejections():
    # One small label table without the hint file.
    stream = invoke("produce", 0, 0)
    invoke("verify", 0, 0, data=stream)
    invoke("verify", 0, 0, data=stream[:-32], reject=True)
    invoke("verify", 0, 0, data=stream+b"0\n", reject=True)
    rows = stream.splitlines()
    idx = next(i for i in range(1, len(rows)) if rows[i].startswith(b"0 "))
    first = rows[idx].split()
    first[1] = b"0"  # k must be positive
    rows[idx] = b" ".join(first)
    invoke("verify", 0, 0, data=b"\n".join(rows)+b"\n", reject=True)
    invoke("produce", 0, 0, "--guided", data=b"", reject=True)
    print("Rejected truncated, extended and corrupted certificates and missing hints")


def check_large(fresh, jobs):
    hints = None if fresh else load_hints()
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        def process(i):
            if fresh:
                stream = invoke("produce", i, "--record", Path(tmp) / f"{i}.dat")
            else:
                stream = invoke("produce", i, "--guided", data=hints[i])
            return invoke("verify", i, data=stream).decode()

        totals = [0]*11
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for i, row in enumerate(pool.map(process, SLABS)):
                fields = row.split()
                if fields[:2] != ["Slab", str(i)]:
                    raise ValueError("wrong slab")
                counts = [int(fields[j]) for j in (3, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18)]
                totals = [a+b for a, b in zip(totals, counts)]
                print(row, end="", flush=True)
        if totals[0] != 6888000:
            raise ValueError("unexpected number of roots")
        print("Total roots", totals[0], "total leaves", sum(totals[1:7]))
        print("Leaves by depth", *totals[1:7])
        print("Swings", totals[7], "relays", totals[8], "bridges", totals[9],
              "successive cuts", totals[10])
        if fresh:
            save_hints(Path(tmp), BUILD / "hints.xz")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="search without hints")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("the worker count must be positive")
    print(invoke("small").decode(), end="")
    check_printer()
    check_rejections()
    check_large(args.fresh, args.jobs)


if __name__ == "__main__":
    main()
