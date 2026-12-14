# Lean verification of the insertion criterion and the nesting index

[Mathematical proof](proof.pdf) · [Source directory](../formal/MathResearch/Insertion/) · [Project setup](../formal/) · [Axiom report](../formal/MathResearch.lean)

The starting point is the same [word model and two operations](../formal/MathResearch/Nesting.lean) used for [the minimum-length conjecture](../nesting/). A word on $n$ letters has ordered endpoints for each label in `Fin n`. All $2n$ positions are distinct and in range. The [block correspondence](../formal/MathResearch/Blocks.lean) proves that the endpoint tests give literal repeats and returns, and that deleting their union implements simultaneous removal of the maximal blocks.

## Insertion and stability

The following declarations are in `MathResearch.Nesting.Word`.

| Declaration | What it proves |
| --- | --- |
| [`index_formula`](../formal/MathResearch/Insertion/Timing.lean) | An index $k$ is equivalent to attainability and optimality of the score $n-k$ under the arrow and triple tests. The proof runs the actual simultaneous rounds. |
| [`augment_old`, `augment_to` and `augment_from`](../formal/MathResearch/Insertion/Gaps.lean) | Inserting at $p\le q$ places the new letter at positions $p,q+1$. The arrows are exactly those in equation (2). |
| [`Slot.extend`, `Timing.remove` and `Timing.slot`](../formal/MathResearch/Insertion/Slots.lean) | Adding and removing the fresh letter translate between timings and feasible slots. |
| [`insertion_bounds`, `covered_iff` and `uncovered_iff`](../formal/MathResearch/Insertion/Stability.lean) | Every pair preserves the index or raises it by one. The preserving pairs are precisely the covered ones. |
| [`question_one`](../formal/MathResearch/Insertion/Stability.lean) | Stability under all insertions is equivalent to coverage of all gap pairs by optimal timings on the old word. |
| [`one_stable` and `pairs_counterexample`](../formal/MathResearch/Insertion/Pairs.lean) | The adjacent-pair example of the thesis works at order one. Gaps 1 and 3 raise its index to two at every larger order. |
| [`stable_one_iff` and `pairs_covered_iff`](../formal/MathResearch/Insertion/Unit.lean) | Complete index-one classification and exact preserving-segment condition for adjacent pairs. |
| [`pairs_count`](../formal/MathResearch/Insertion/Count.lean) | For $n>0$ the sum over second gaps of the numbers of preserving first gaps is $5n+1$. |
| [`Capacity.cubic` and `stable_every_saving`](../formal/MathResearch/Insertion/Infinite.lean) | The one-round capacity bounds the order by its cube. Maximizing the order realizes a stable word at each prescribed saving. |
| [`five_stable`, `eleven_stable` and `witness_extension`](../formal/MathResearch/Insertion/Examples.lean) | The three displayed words are stable. The 20-letter witness uses [rectangles of gaps](../formal/MathResearch/Insertion/Patch.lean) and four retained old letters per rectangle. |

## A verified algorithm

In the subnamespace `Intervals`, the relations $F,H,A$ first describe attainable scores. The maximization and the caching of values are then verified separately.

| Modules | Result |
| --- | --- |
| [Heights](../formal/MathResearch/Insertion/Heights.lean) and [Regions](../formal/MathResearch/Insertion/Regions.lean) | Separation of the last level, restriction to intervals and independent concatenation. |
| [Return](../formal/MathResearch/Insertion/Return.lean) | `return_step` splits a return at its outer letter. |
| [Chain](../formal/MathResearch/Insertion/Chain.lean) and [Repeat](../formal/MathResearch/Insertion/Repeat.lean) | `repeat_step` appends a member to both halves. `A.finish` restores the central gap. |
| [Forest](../formal/MathResearch/Insertion/Forest.lean) | `forest_step` covers every interval by a return case, a split or a spanning repeat. |
| [Maxima](../formal/MathResearch/Insertion/Maxima.lean) and [Index](../formal/MathResearch/Insertion/Index.lean) | `table_exact` proves optimality at each height. `index_correct` proves the computed value is the true minimum number of operations. |
| [Tabulate](../formal/MathResearch/Insertion/Tabulate.lean), [FastBlocks](../formal/MathResearch/Insertion/FastBlocks.lean) and [Fast](../formal/MathResearch/Insertion/Fast.lean) | `fill_eq` proves correctness of filling by rank. `run_eq` and `fast_correct` identify the array-backed implementation with the verified recurrence. |

The final statement is unconditional for every well-formed word, including the empty one.

```lean
theorem fast_correct (w : Word n) : w.HasIndex (fastIndex w)
```

Run `make lean` for the proofs. Run `make lean-index` to evaluate [six examples](../formal/RunIndex.lean) and compare against `1, 2, 4, 9, 17, 17`. These evaluations are separate from the proofs. The reverse traversal in Theorem 4, operation and space counts, and the C++ translation are outside the Lean claims. See the [independent checks](checks.txt).
