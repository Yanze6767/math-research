# A marked edge at the extremes of the genus range

[11-page proof](proof.pdf) · [LaTeX](proof.tex) · [Lean guide](formal.md) · [Analyzer](analyze.py) · [Test results](checks.txt) · [Sources](../SOURCES.md#marked-edges-at-extremal-genera) · [Contributions and AI use](../AUTHORSHIP.md)

[Arredondo's Question 2, p. 43 (2014)](https://digitalcommons.usf.edu/etd/4979/) asks when an edge can retain a specified boundary behavior at an extreme of the genus range. Each letter of the word is a rigid vertex. Each edge has two sides that may lie on **one boundary** or **two distinct boundaries**. There are two rotations at each vertex.

- The **minimum property** requires a minimum-genus rotation with one boundary along each edge that ever has this behavior.
- The **maximum property** requires a maximum-genus rotation with two boundaries along each edge.

The rotation may depend on the edge. These two properties are independent.

| Word | Minimum property | Maximum property | Range |
| --- | --- | --- | --- |
| `ABAB` | Yes | Yes | 1 |
| `ABACBC` | No | No | 1–2 |
| `ABACBDCD` | No | Yes | 1–2 |
| `ABACBDECDE` | Yes | No | 2–3 |

## Try a marked edge

Run from the repository root with Python 3.8 or newer. The analyzer uses only the standard library.

```sh
python3 edges/analyze.py ABACBC --counts --witness 1
printf '10 20 10 30 20 30\n' | python3 edges/analyze.py --labels --summary
```

Gap `k` is immediately before visit `k`, numbered from zero. Gap zero is the closure edge. The two occurrences of A in `ABACBC` are at positions 0 and 2.

| Gaps | Genus 1 with one boundary | Genus 1 with two | Genus 2 with one | Genus 2 with two |
| --- | ---: | ---: | ---: | ---: |
| 0 and 3 | 0 | 4 | 4 | 0 |
| 1, 2, 4 and 5 | 2 | 2 | 4 | 0 |

The entries count rotations **per gap**. Gap zero has a single boundary in some rotations, all of genus two. This is precisely why the hypothesis about minimum genus in [Buck et al., Lemma 14](https://doi.org/10.37236/3825) matters. The journal paper already corrects the [earlier wording, Lemma 3.7(ii)](https://arxiv.org/pdf/1211.4939v1#page=11).

The default output shows which combinations occur. Add `--counts` for exact frequencies or `--summary` to print only the two graph-level answers and the number of failures. The optional `--witness K` prints one bit string per attainable combination at gap K. In order of first appearance, a zero uses the cyclic order (incoming first, incoming second, outgoing first, outgoing second) and a one uses the reverse. At gap 1, `010` gives genus one and one boundary along that edge.

## The general criterion

Let $A$ be binary interlacement adjacency, $c=A\mathbf 1$ and $a_i$ the bit recording whether letter $i$ straddles the marked gap. Take Wang's [bordered form](https://doi.org/10.5281/zenodo.23434456) with central block $B(x)$ at rotation $x$. Write

$$
2d=\operatorname{rank}_{\mathbb F_2}(B(x)+ac^T+ca^T).
$$

If the genus is $g$, then $d=g-1$ for one boundary at the edge and $d=g$ for two. This follows by removing the marked edge from each interval cycle using the whole Euler circuit. The radical then detects whether the two sides can have different boundary colors.

[Section 2](proof.pdf#page=3) gives two subspace criteria. [Section 3](proof.pdf#page=4) computes a table indexed by $(g,d)$ for each edge. The paired rows of Wang's Theorem 6.1 are shifted by the root row at exactly the straddling letters. The root enters the span only at the final rank comparison.

1. If any occupied cell has $d<g$, the lowest occupied genus must also have such a cell.
2. The highest occupied genus must have a cell with $d=g$.

Each property holds exactly when its test passes at every gap. [Lean verifies both equivalences](../formal/MathResearch/Edge/Question.lean). For the maximum property alone, the symbolic kernel in [Section 5](proof.pdf#page=6) tests all edges with a single matrix.

## Graph descriptions at small genus

Two letters interlace if their visits alternate. Call a letter isolated if it interlaces no other letter.

- At minimum genus at most one, split at isolated letters by replacing a cyclic word `x U x V` with the two closed pieces `U` and `V`. Repeat and discard empty pieces. The minimum property holds if and only if each remaining piece has all interlacement degrees even or is a clique.
- At maximum genus at most two, the maximum property fails if and only if the nonisolated letters induce a star with at least two leaves.
- At interlacement rank two, the first test reduces to all degrees even or exactly two nonisolated letters. The second is the same star test.

The [proof](proof.pdf#page=7) includes an exact count for every gap of a star and distinguishes splitting at an isolated letter from taking connected components.

## Checks and cost

The grouped decision algorithm takes $n\,2^{r^2+O(r+1)}$ elementary operations for all gaps, with $r$ the binary interlacement rank. This is linear in $n$ for fixed $r$ and can become expensive when $r$ grows. Exact counts use large integers. The Python implementation uses dictionaries and reduced binary bases. A separate pass for a requested witness keeps a predecessor at each step.

Run `make check-edges`. The [audit](check.py) traces boundary cycles for all 11,464 ordered matchings through six letters. It compares all marked frequencies and both decisions, and checks the structural tests whenever their hypotheses hold. It also verifies selected witness masks by direct traversal. Further checks include stars on 2,000 and 2,001 letters and a word with 10,000 marked edges.

This is an AI-assisted research draft awaiting independent review. The [source guide](../SOURCES.md) records related results and the limits of the literature search.
