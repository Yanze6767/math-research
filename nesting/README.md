# The first failure of Arredondo's shortest-word conjecture

[Full proof (PDF)](proof.pdf) · [LaTeX](proof.tex) · [Lean proof](../formal/MathResearch/Minimum.lean) · [Three witnesses](witnesses.txt) · [Results](checks.txt) · [Sources](../SOURCES.md) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**Result.** The minimum length for nesting index 17 is **40**, two characters below the prediction. The conjectured minimum holds at every smaller positive index. This is an AI-assisted draft awaiting independent review.

## The counterexample

```text
ABCDEFGHIJKLMNOPDCQIGRSTLKBAPOSFEQJHTRNM
```

Each of the 20 letters occurs twice. A single deletion removes both copies of one letter. A round simultaneously deletes all maximal contiguous repeats $UU$ and returns $UU^R$, where $U$ has distinct letters. The minimum number of steps is the nesting index.

[Ryan C. Arredondo's 2014 thesis](https://digitalcommons.usf.edu/etd/4979/), Chapter 6, Conjecture 1, p. 42, predicts length $2(k+\lfloor\sqrt{k-1}\rfloor)$ for index $k$. We use that explicit statement. The final paragraph on p. 13 of the [2013 preprint](https://arxiv.org/pdf/1311.3543v1#page=13) prints a minus sign. [Lukas Nabergall's 2017 thesis](https://digitalcommons.usf.edu/etd/6912/), p. 55, records the plus-sign conjecture as unresolved.

## Why the index is exactly 17

Keep only `ABCD` by 16 single deletions. The remaining return `ABCDDCBA` takes one round.

For the other direction, join two letters if their occurrences alternate. Let $X$ consist of the letters removed by rounds. No edge connects different deleted blocks, and the graph on each block is complete or edgeless. Thus $X$ induces a disjoint union of cliques. Projecting the reduction onto $X$ still gives a schedule of disjoint blocks, even if we relax the maximality requirement.

The [proof, pp. 2–5](proof.pdf#page=2), classifies the largest possible sets by the first selected letter and its selected neighbors. The table below also gives the counts obtained independently by [the graph checker](check.py).

| Letters in $X$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Possible cluster sets | 1 | 20 | 190 | 583 | 673 | 220 | 8 |
| Fewest projected rounds | 0 | 1 | 1 | 1 | 1 | 2 | 3 |

No larger set is possible. All eight six-letter restrictions have the same form after relabeling. From `CGMCGRSTSTRM` the three successive blocks are `STST`, `RR` and `CGMCGM`. In every case $|X|$ exceeds the number of rounds by at most three. The reduction therefore costs at least $20-3=17$.

## Why this is the first failure

Write $m(k)$ for the minimum number of **distinct letters**, half the length. The proof on pp. 6–8 shows that every word with at least 2, 6, or 12 letters admits savings of at least 1, 2, or 3 steps respectively. The examples of sizes 5 and 11 come from Arredondo, pp. 42–43. Restricting a word cannot increase its savings, so the three witnesses determine all these minima.

| Index $k$ | $m(k)$ |
| --- | --- |
| 1 | 1 |
| 2 through 4 | $k+1$ |
| 5 through 9 | $k+2$ |
| 10 through 17 | $k+3$ |

The note also answers the separate bounded-multiplicity question on p. 14 of the 2013 preprint. Concatenating returns according to compositions of $n$ gives $2^{n-1}$ distinct normalized words with the same edgeless circle graph and index one.

To see the lower bounds, suppose at most $d$ letters can be retained for a final round, with $d=2$ or $3$. Cut at the penultimate first occurrence of a letter. At most $d-2$ intervals can end before that point, since any $d-1$ of them would combine with the last two starters in one round. Apart from the last starter, all remaining intervals meet the cut. By the [Erdős–Szekeres theorem](https://www.numdam.org/item/CM_1935__2__463_0/) there are at most $d^2$ such intervals. This gives $n\le d^2+d-1$. The [paper, p. 6](proof.pdf#page=6) gives the full proof by ranks.

## Reproduction

The [Lean project](../formal/) verifies the exact index of the 40-character witness, proves a matching lower bound on the size of every word with index 17, and verifies the conjectured minimum for every smaller positive index. The combined statement is [`MathResearch.Nesting.first_failure`](../formal/MathResearch/Minimum.lean). Run `make lean` to build the proofs and display their axiom dependencies.

Run `make check-nesting` at the repository root with Python 3.8+ and a C++17 compiler.

- [check.py](check.py) independently derives crossing relations, checks the classification tables and tests every possible family of disjoint blocks on each projected word.
- [audit.cpp](audit.cpp) applies the original two rules directly on **all 1,048,576 restrictions** of the main word, including the empty word. It also checks the two smaller examples.
- [checks.txt](checks.txt) contains the expected output of both implementations. The proof can be read without running either program.

## How the word was found

The search used [PySAT](https://doi.org/10.1007/978-3-319-94144-8_26) with [CaDiCaL 1.9.5](https://github.com/arminbiere/cadical/releases/tag/rel-1.9.5). The first endpoints were ordered alphabetically. Boolean variables compared second endpoints to each other and to later first endpoints. We excluded five-letter restrictions that were concatenations of blocks, then excluded endpoint orders admitting larger savings in several rounds. Only the resulting word is used in the argument. Neither script requires the solver.

The [pattern recurrence index note](../double-words/) studies a different operation that permits a gap between the two halves.
