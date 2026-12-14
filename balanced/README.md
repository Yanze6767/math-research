# Equal frequencies for two consecutive genera

[Five-page PDF](proof.pdf) · [LaTeX](proof.tex) · [Lean proof](formal.md) · [Local check](check.py) · [Closed-graph audit](audit.cpp) · [Output](checks.txt) · [Source notes](../SOURCES.md#equal-frequencies-for-two-consecutive-genera) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

[Ryan C. Arredondo, Conjecture 2, p. 43 (2014)](https://digitalcommons.usf.edu/etd/4979/) asks whether, whenever a simple assembly graph on $n$ vertices has genus range $[m,m+1]$, one can realize both genera equally often on the same number of vertices.

**The proposed classification is exact.** There is a word on $n\ge1$ labels with $2^{n-1}$ rotations of each genus $m,m+1$ if and only if

$$
m\ge1\qquad\text{and}\qquad n\ge2m+1.
$$

Thus the conjecture holds for every positive lower genus and fails if zero is included. This AI-assisted proof is awaiting independent review.

## Which rotations count?

Read a double occurrence word cyclically. Consecutive letters are joined by an edge. The two passages through each letter must run straight across its vertex, leaving two local cyclic orders. Each of the $2^n$ choices counts once, even when two choices give equivalent surfaces. By the thesis convention on pp. 6–7 and 23, the graph has one transverse Euler circuit and no endpoints.

For $b$ boundary components, $2g+b=n+2$. A rotation of genus $m+1$ therefore needs $n\ge2m+1$. The [annulus problem](../chord-genus/) uses a different graph with $4^n$ choices.

## The construction for every positive minimum

Start with `a _ a`, where the underscore is a gap. For each $i=1,\dots,m$, fill the gap with $c_i$ and append a new gap followed by $p_i,c_i,p_i$. Remove the last gap and read cyclically. The word has $2m+1$ distinct labels.

| $m$ | Word after relabeling | Frequencies |
| --- | --- | --- |
| 1 | `121323` | 4 each at genera 1 and 2 |
| 2 | `1213424535` | 16 each at genera 2 and 3 |
| 3 | `12134245636757` | 64 each at genera 3 and 4 |

Reverse both local rotations at $c_m,p_m$. The proof tracks the four open ends at the beginning, the gap and the end. Before closing, their strands always form one four-cycle. The two reversals switch the order of the last two ends in that cycle. Closing the gap and the word gives one boundary component for one mask and three for its partner. Hence the pairing exchanges the two genera.

For larger $n$, append fresh adjacent pairs. Each doubles both counts by [Arredondo, Corollary 4.3](https://digitalcommons.usf.edu/etd/4979/).

## Why zero fails

The range $[0,1]$ occurs for `123123` with frequencies 2 and 6. The conjecture allows a different word, so a single unbalanced example does not suffice. [Wang, Theorem 6.5, formula (27)](https://doi.org/10.5281/zenodo.23434456) implies that **every** word with this range has planar fraction at most $1/4$. Section 3 of the [proof](proof.pdf#page=4) gives a direct derivation by binary boundary colorings, related to [Simon's framing count](https://arxiv.org/pdf/2310.08806v4#page=12).

## Formal verification

[`word_classification` and `word_zero_case`](../formal/MathResearch/Rigid/Positions.lean) prove both statements on ordinary double occurrence words of length $2n$. The [formal model](formal.md) explains the two rotations at each vertex, the reconstruction of boundary colors, and the removal of auxiliary gaps. Run `make lean` at the repository root.

## Reproduce the checks

Run `make check-balanced` at the repository root. Python checks the four local permutations, all 24 transfers, the paired closures and the adjacent-pair rule. C++ independently traces every face of the closed graph for 146,599 pairings of numbered positions through seven vertices, covering 17,994,614 masks. A separate check tests the two-vertex involution on 36 constructed words through 21 vertices. The proof works for arbitrary size.
