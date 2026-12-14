# Lean guide to near-Langford sequences

[Statement and example](README.md) · [Paper](proof.pdf) · [Source directory](../formal/MathResearch/Langford/) · [Full axiom report commands](../formal/MathResearch.lean)

## The statements

In the namespace `MathResearch.Langford` the file [Nordh.lean](../formal/MathResearch/Langford/Nordh.lean) gives three equivalences.

| Theorem | Parameters | Conclusion |
| --- | --- | --- |
| `near_langford` | $0<a<m<b$ | A perfect word with letter set $[a,b]\setminus\{m\}$ exists exactly when $S\equiv n\pmod2$ and $S\le n^2$, where $n=b-a$ and $S$ is the sum of the letters counted once each. |
| `sum_tests` | $a,n>0$ and $0\le r\le n$ | The same equivalence with $b=a+n$ and $m=a+r$, allowing an endpoint omission. |
| `criterion` | The same inclusive domain | The equivalent residue and size tests on [page 2](proof.pdf#page=2). |

The first statement uses the strict inequalities in [Nordh's definition on p. 16](https://arxiv.org/pdf/math/0506155v1#page=16). It quantifies over actual words. [Skolem/Words.lean](../formal/MathResearch/Skolem/Words.lean) defines `Perfect` using an equivalence for every position. Each letter occurs at exactly two positions that differ by its value.

## How the proof fits together

1. [Words.lean](../formal/MathResearch/Langford/Words.lean) defines the distance set and the two arithmetic tests. Its `read_word` turns a [packing](../formal/MathResearch/Near/Pack.lean) into a perfect word. Each positive distance gives two distinct endpoints, and different letters cannot share a position. There are $n$ letters, so the chosen endpoints exhaust the $2n$ positions.
2. [Necessary.lean](../formal/MathResearch/Langford/Necessary.lean) evaluates the distance sum and the sum of the absolute deviations of positions from $n$. The lemmas `parity_iff` and `density_iff` put the tests in the form used by the construction. The proof of `necessary` applies [`Near.sum_parity` and `Near.sum_bound`](../formal/MathResearch/Near/Necessary.lean) to the matching encoded by a perfect word.
3. [Linear.lean](../formal/MathResearch/Langford/Linear.lean) evaluates nonnegative affine forms in three variables. [Slots.lean](../formal/MathResearch/Langford/Slots.lean) places consecutive blocks and proves that extracting one leaves disjoint available intervals.
4. In [Track.lean](../formal/MathResearch/Langford/Track.lean), `reverse_pair` realizes a step-two progression by pairing equal blocks in opposite orders. The lemma `track` combines such pairs and preserves the remaining space. [Plan.lean](../formal/MathResearch/Langford/Plan.lean) checks the board length and the three progressions. Its theorem `accepted` establishes a packing for every evaluation of an accepted family.
5. [Branches.lean](../formal/MathResearch/Langford/Branches.lean) proves `Family.split_ok` for the subdivisions on [page 4](proof.pdf#page=4). The theorem `verified` uses induction on a tree to lift the leaf proofs to its root. [Roots.lean](../formal/MathResearch/Langford/Roots.lean) places each admissible input into a residue class in one of four regions. For $r=0$ it first changes $(a,n,0)$ to $(a+1,n,n)$, preserving the distance set.
6. [All.lean](../formal/MathResearch/Langford/All.lean) assembles `region0` through `region3`. Each residue class either fails parity or has a verified tree. [Nordh.lean](../formal/MathResearch/Langford/Nordh.lean) combines these results with necessity and `read_word`.

## The certificate

The thirteen `Cases*.lean` files contain the trees as text. [Read.lean](../formal/MathResearch/Langford/Read.lean) implements `strips%`, an elaborator that translates a string to a candidate `Tree`. The parser supplies data only. In each row `decide +kernel` checks the resulting tree against the specific family in the theorem. The soundness argument applies to *any* tree that passes this check.

For example, [row 1211](../formal/MathResearch/Langford/Cases12.lean#L148-L157) starts with branch 6. Go right, then take the left child of branch 10 twice. The leaf on line 157 gives the coefficients on [page 5](proof.pdf#page=5). The [format on page 6](proof.pdf#page=6) also supports checking the data by hand.

The theorem covers all sizes. The maximum of 19 labels, the depths, the number of leaves and the runtime estimates concern the supplied data and algorithms. The [Python check](check.py) computes the counts and verifies the coefficient identities separately. Neither Python nor the layout search is needed to build the theorem.

## Rebuild

From the repository root with [Elan and the pinned dependencies](../formal/) available, run

```sh
cd formal
lake build MathResearch.Langford.Nordh
```

For all manuscripts and the explicit axiom report, continue in `formal/` with

```sh
lake build
lake env lean MathResearch.lean
```

The report for `near_langford`, `sum_tests` and `criterion` lists only `propext`, `Classical.choice` and `Quot.sound`. The [source notes](../SOURCES.md#near-langford-sequences) address the separate question of prior work.
