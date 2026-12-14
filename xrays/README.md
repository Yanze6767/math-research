# Long runs in unique permutation X-rays

[4-page paper](proof.pdf) · [LaTeX](proof.tex) · [Lean guide](formal.md) · [Enumeration](check.py) · [Results](checks.txt) · [Sources](../SOURCES.md#permutation-x-rays) · [Contributions and AI use](../AUTHORSHIP.md)

A permutation matrix has one 1 in each row and each column. Its X-ray lists the sums on the antidiagonals, from the upper left to the lower right. Its degeneracy is the number of permutations with this list.

At the [end of §3, p. 5 (2005)](https://arxiv.org/pdf/math/0506334v1#page=5), **Bebeacua, Mansour, Postnikov and Severini** conjectured that a uniquely determined permutation cannot have three consecutive nonzero X-ray coordinates. **The least counterexample has order nine. In fact the run can be arbitrarily long.**

## The two smallest counterexamples

These are the complete list at order nine. The permutations use labels 1 to 9.

```text
Permutation    X-ray
649281753      0 0 0 0 2 2 0 0 0 0 2 2 1 0 0 0 0
753928164      0 0 0 0 1 2 2 0 0 0 2 2 0 0 0 0 0
```

Turning the matrix through 180 degrees takes one to the other. In the first row the entries at positions 11 through 13 are positive. The [diagram](proof.pdf#page=1) locates all nine ones and shows how they contribute to the X-ray.

## Constructing a run of any length

For a desired length $k\ge1$ put $m=k-1$ and $n=4m+1$. **Use zero-based labels** $0,\ldots,4m$ below. Fix $3m$ and take two transpositions for each $0\le r<m$.

| Outside index | Middle partner | Antidiagonal sum index |
| --- | --- | --- |
| $m-1-r$ | $m+2r+1$ | $2m+r$ |
| $4m-r$ | $m+2r$ | $5m+r$ |

The two types of middle partner cover $[m,3m-1]$ exactly. Each transposition contributes two to its antidiagonal. The fixed point adds one at $6m$, so the run from $5m$ through $6m$ has length $k$. For $m=2$ we recover the first example.

### Why the matrix is forced

Assume only nonnegative entries with all row and column sums equal to one. Except for the singleton $3m$, the indices outside the middle block can pair only with middle indices. Indeed every other choice has an antidiagonal sum prescribed to be zero. The outside rows fill the middle columns, and the outside columns fill the middle rows. The index $3m$ must pair with itself, exhausting the sum at $6m$.

Write the middle index as $m+z$ and the outside index as either $4m-a$ or $m-1-a$. The required antidiagonals then give $z=a+r$ or $z=a+r+1$, respectively. At $z=0$ only the first case with $a=r=0$ is possible. It fills the two symmetric cells and exhausts that outside index and sum. At $z=1$ only the second case with $a=r=0$ remains. The same argument repeats at $2t,2t+1$ because all smaller ranks are exhausted. See [page 2](proof.pdf#page=2) for the induction.

A [second proof](proof.pdf#page=3) uses a linear function of the antidiagonal sums with a unique minimum at this matrix. Lean verifies the weights, the exact X-ray, the refutation, arbitrary run lengths and the two smallest examples with their completeness proof.

## Reproduce the result

From the repository root, the following commands rebuild the checks independently.

```sh
make check-xrays
make pdf-xrays
cd formal
lake build MathResearch.XRay.Classification
```

[Python](check.py) groups all 409,113 permutations of orders 1 to 9 by their sorted antidiagonal indices. It also checks 5,454,101 cells of the certificate for $0\le m\le100$. The [formal proof](formal.md) covers all $m$ and uses a separate exhaustive check for the two smallest examples.

**Scope and credit.** The binary X-ray problem in §4 of the source is separate. We do not give a general classification of permutations determined by their X-rays. This is an AI-assisted draft awaiting independent review. The [source notes](../SOURCES.md#permutation-x-rays) document the literature search, the role of the earlier dual inequalities and the limits of the search.
