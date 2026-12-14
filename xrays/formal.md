# Lean verification of the permutation X-ray results

[Paper](proof.pdf) · [Definitions](../formal/MathResearch/XRay/Basic.lean) · [Main statements](../formal/MathResearch/XRay/Unbounded.lean) · [Completeness](../formal/MathResearch/XRay/Classification.lean) · [Full project](../formal/)

All results use the namespace `MathResearch.XRay`. A permutation is a bijection of `Fin n`. The coordinate `xray p s` counts all rows $i$ with $i+p(i)=s$. It is defined for every natural $s$, with zeros beyond the board. `degeneracy` counts permutations having this same function. The conjecture `adjacency` forbids any three consecutive positive coordinates within the board when this count is one. This is the [unnumbered conjecture of §3](https://arxiv.org/pdf/math/0506334v1#page=5).

## What is proved

| Claim | File and declarations |
| --- | --- |
| The partner rule gives an involution and the order-nine example has the stated one-line notation. | [Family](../formal/MathResearch/XRay/Family.lean) · `perm_iff`, `involution`, `family_two` |
| Formula (1) and the run of $m+1$ entries hold for every $m$. | [Runs](../formal/MathResearch/XRay/Runs.lean) · `low`, `high`, `center`, `support_iff`, `long_run` |
| The weights on page 3 give nonnegative slack with equality precisely on the graph. | [Weights](../formal/MathResearch/XRay/Weights.lean) · `certificate`, `unique` |
| The weighted X-ray has a unique minimizer among doubly stochastic matrices over any linearly ordered commutative ring. | [Doubly](../formal/MathResearch/XRay/Doubly.lean) · `ray_grid`, `exposed_doubly`, `unique_doubly` |
| The order-nine permutation violates adjacency. Every positive length $k$ occurs in order $4k-3$. | [Unbounded](../formal/MathResearch/XRay/Unbounded.lean) · `counterexample`, `refutation`, `unbounded` |
| A half turn gives the other, distinct counterexample. | [Turn](../formal/MathResearch/XRay/Turn.lean) · `turned`, `turn_unique`, `turned_two`, `other`, `distinct` |
| The least order is nine and these two permutations are the only counterexamples at that order. | [Classification](../formal/MathResearch/XRay/Classification.lean) · `first_order`, `classification` |

The proof uses the integer certificate from page 3. The alternative reconstruction by induction on page 2 is a mathematical proof in the paper.

## How the finite part works

1. [Check](../formal/MathResearch/XRay/Check.lean) proves that every permutation of degeneracy one is an involution by transposing the matrix, as in §3 of the original paper. The recursion assigns fixed points and transpositions and is proved to cover every involution. A bit mask records which sums occur. Any run of three triggers a check.
2. [Search](../formal/MathResearch/XRay/Search.lean) verifies each successful alternative assignment by constructing a bijection from it. All columns and all occurrences of the prescribed sums must be consumed, with at least one changed cell. The alternative need not be an involution. Soundness of a successful search is enough.
3. [Exhaust](../formal/MathResearch/XRay/Exhaust.lean) and [Nine](../formal/MathResearch/XRay/Nine.lean) check the finite recursion with `decide +kernel`. The second computation allows exactly the two listed permutations through without an alternative. [Classification](../formal/MathResearch/XRay/Classification.lean) proves both implications and combines the results with the general construction.

The [Python enumeration](check.py) is independent. It supplies no data to Lean.

## Rebuild

Run the following from the repository root with Elan installed.

```sh
cd formal
lake build MathResearch.XRay.Classification
lake build
lake env lean MathResearch.lean
```

The first command after changing directory covers the entire X-ray proof. The last two cover all topics and print the [axiom report](../formal/MathResearch.lean). The statements above use only a subset of `propext`, `Classical.choice` and `Quot.sound`. The project pins Lean and mathlib 4.24.0.
