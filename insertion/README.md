# The nesting index under insertion

[9-page proof](proof.pdf) · [LaTeX](proof.tex) · [Lean guide](formal.md) · [C++17 implementation](analysis.hpp) · [Audit](audit.cpp) · [Results](checks.txt) · [Sources](../SOURCES.md#the-nesting-index-under-insertion) · [Contributions and AI use](../AUTHORSHIP.md)

**Two questions from 2013–14.** Arredondo [asked for a faster algorithm](https://arxiv.org/pdf/1311.3543v1#page=7) to compute the nesting index. His [2014 thesis, Question 1 on pp. 42–43](https://digitalcommons.usf.edu/etd/4979/), asks which double occurrence words keep their index under every insertion of a fresh letter twice.

The [proof](proof.pdf) gives a polynomial algorithm and an exact criterion using only the original word. We call a word satisfying the criterion *stable*. For every integer $s\ge 0$, some stable word on $n\ge s+1$ letters has nesting index $n-s$.

| Output on a word with $n$ distinct letters | Time | Space |
| --- | --- | --- |
| Exact nesting index | $O(n^4)$ | $O(n^2)$ |
| Index and the effect of **every** insertion | $O(n^5)$ | $O(n^3)$ |

These bounds apply to the interval algorithms on a paired input, counting operations on machine words large enough to hold an endpoint or score. The algorithm for all insertions makes one reverse pass over the original tables.

## Try the example

```sh
make build/nesting-index
./build/nesting-index AABB
./build/nesting-index --index AXABXB
printf '10 20 30 40 20 50 40 10 50 30\n' | ./build/nesting-index --labels --index
```

The first command after compilation prints this table. The other two print 2 and 4. Each byte of a word is one label by default. Use `--labels` for whitespace-separated labels on standard input. Each label must occur exactly twice.

```text
Nesting index: 1
Rows p and columns q are gaps 0 through 4. A dot preserves the index. A plus raises it by one.
...++
 ..++
  ...
   ..
    .
Preserving pairs: 11 of 15
```

Gap $p$ has $p$ original positions before it. Both ends may use the same gap. At row 1, column 3, the new letter `X` gives `AXABXB`. It crosses two disjoint pairs, which prevents a one-round reduction. This corrects the adjacent-pair example on p. 43 of the thesis. In fact, the only stable word of index one is `AA` up to renaming. On $1122\cdots nn$ exactly $5n+1$ gap pairs preserve index one for $n\ge1$.

## The criterion

A single deletion removes both copies of a letter. A round removes all maximal contiguous repeats $UU$ and returns $UU^R$ simultaneously, for nonempty $U$ with distinct letters. The nesting index is the minimum number of steps to reach the empty word.

Draw an arrow $x\to y$ if an endpoint of $y$ lies strictly inside the interval of $x$. Select a set $X$ of letters to keep for $b$ rounds. Number those rounds in decreasing order, ending at 0. Assign each selected letter a round $t_x$.

1. Each arrow inside $X$ must satisfy $t_x\le t_y$.
2. Suppose a letter hits two distinct others at the same time as itself. The three must cross in pairs, or the first must contain two nested intervals.

The largest possible $|X|-b$ equals $n$ minus the index. An insertion preserves the index exactly when **some maximizing assignment** can place the new letter in an existing round while passing the same tests. All other insertions raise the index by one. The preserving set is the union over maximizing assignments. A different assignment can be optimal for each gap pair.

To compute the maximum, separate the last round from the earlier ones. Earlier letters cannot straddle a last-round endpoint. Independent choices therefore fill the gaps of each repeat or return. The [recurrences on pp. 4–5](proof.pdf#page=4) optimize these choices on intervals. The [reverse pass on pp. 6–7](proof.pdf#page=6) follows all maximizing choices and tests where an extra letter can fit.

## Verification

```sh
make check-insertion
make lean
make lean-index
```

- The [independent recurrence](audit.cpp) tries both original operations. Through seven letters it checked 146,600 words, including the empty word, and 17,229,712 insertions. The positive-size index histograms match Arredondo's Table 1. Renaming is the only symmetry used.
- The [three explicit examples](../nesting/witnesses.txt) have indices 4, 9 and 17. The audit also recomputes every extension using the scalar interval algorithm. All preserve the respective index.
- [Lean](formal.md) proves the characterization, existence, counting formula and scalar algorithm for all sizes, and verifies stability of all three examples. The reverse pass and resource bounds are proved in the manuscript. The C++ implementation is tested separately.

This is an AI-assisted draft awaiting independent review. See the [literature record](../SOURCES.md#the-nesting-index-under-insertion) for the exact questions, prior results and the scope of the search.
