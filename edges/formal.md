# Lean verification of the two edge criteria

[Mathematical proof](proof.pdf) · [Question 2, p. 43](https://digitalcommons.usf.edu/etd/4979/) · [Lean sources](../formal/MathResearch/Edge/) · [Build instructions](../formal/) · [Axiom report](../formal/MathResearch.lean)

The main declaration is [`MathResearch.Rigid.Edge.word_criteria`](../formal/MathResearch/Edge/Question.lean). It proves both equivalences on a double occurrence word of arbitrary length $2n$. The two tests refer to a table computed on spans of binary vectors. The definition of the requested properties refers directly to rotations, boundary components and Euler genus.

## What the statements quantify over

A word gives each of $n$ letters two distinct positions between zero and $2n-1$. The [layout](../formal/MathResearch/Rigid/Positions.lean) has exactly these slots. A rotation mask chooses one of the two cyclic orders at each letter. The [boundary model](../formal/MathResearch/Rigid/Boundary.lean) identifies the directed sides of bands according to local turns and closes the circuit. A boundary component is an equivalence class. The [Euler identity](../formal/MathResearch/Rigid/Euler.lean) gives the genus. The companion [guide to the rigid model](../balanced/formal.md) explains these conventions.

- [`Unifacial D s k`](../formal/MathResearch/Edge/AtEdge.lean) says the two sides of the edge just before slot `k` lie in the same class for mask `s`. This is a local statement. Other boundary components can be present.
- [`AtMinimum`](../formal/MathResearch/Edge/Question.lean) assumes this equality for some mask and asks for it at a genus no larger than that of any mask.
- `AtMaximum` asks for unequal classes at a genus no smaller than that of any mask.
- `FirstProperty` and `SecondProperty` quantify over every gap separately. Thus a different mask can be chosen at each gap.

## From edge sides to ranks

| File | Main step |
| --- | --- |
| [Border](../formal/MathResearch/Edge/Border.lean) | `border_rank` relates the change in alternating rank to the vanishing of the first coordinate on the kernel. Compare Wang, Lemma 5.6. |
| [Shear](../formal/MathResearch/Edge/Shear.lean) | `shear_rank` and `shear_confined` control the change of basis that removes the marked edge from the interval cycles. |
| [AtEdge](../formal/MathResearch/Edge/AtEdge.lean) | `same_colors` detects equality of classes by arbitrary binary colorings. `unifacial_iff` translates this to the kernel via the explicit coloring parametrization. `cut_handles` proves equation (3) in its two rank cases. |
| [Space](../formal/MathResearch/Edge/Space.lean) | `gram_rank` identifies the rank computed on a list of rows with the rank on the span. The proof counts distinct restricted linear functionals. |
| [Model](../formal/MathResearch/Edge/Model.lean) and [Lift](../formal/MathResearch/Edge/Lift.lean) | `fromFactor` accepts any realization of interlacement as a binary Gram matrix. `Model.state_types` detects the type by adjoining the root vector to the shifted span. |

The [matrix identity for rigid rotations](../formal/MathResearch/Rigid/Form.lean) and the row construction use [Wang (2026, v2.0), Theorems 5.1–5.3 and 6.1](https://doi.org/10.5281/zenodo.23434456). The specialization `standard` takes the coordinate basis with interlacement itself as the pairing. It needs no rank or factorization hypothesis.

## From spans to frequencies

[Weights](../formal/MathResearch/Edge/Weights.lean) accumulates multiplicities when distinct extensions have the same destination. [Prefixes](../formal/MathResearch/Edge/Prefixes.lean) pairs masks by reversing an unprocessed bit. [Tally](../formal/MathResearch/Edge/Tally.lean) proves `exact_score` for every natural-number-valued test function on final spans. Choosing an indicator gives the desired cell count.

In [Profile](../formal/MathResearch/Edge/Profile.lean), `Model.frequencies` identifies the two generalized frequencies of Arredondo's Definition 4.9. The one-boundary count is zero for genus zero and otherwise equals the cell at $(g,g-1)$. The two-boundary count is the cell at $(g,g)$. In [Question](../formal/MathResearch/Edge/Question.lean), `Model.question_two` proves both tests for every model realizing the matrix. `word_criteria` instantiates the model on actual word positions.

## Structural supplement

[One](../formal/MathResearch/Edge/One.lean) proves that a single-boundary edge requires a nonzero degree-parity vector and at genus one has zero marked matrix. [Step](../formal/MathResearch/Edge/Step.lean) shows how to obtain a single boundary at the following edge. [Propagation](../formal/MathResearch/Edge/Propagation.lean) iterates around the circuit. [Clique](../formal/MathResearch/Edge/Clique.lean) uses the cut equations on triangles.

The statement `clique_of_minimum` assumes no isolated letters, the minimum property, a genus-one rotation and at least one single-boundary edge in some rotation. It concludes that every pair of distinct letters interlaces. The splitting and existence arguments supplying those hypotheses in the small-genus classification are given in the paper.

## Scope

The universal table tests and their correctness are formalized. The recurrence is a mathematical specification using finite sets. The [Python analyzer](analyze.py) implements reduced bases, a sweep for rank factorization, grouping, caching and optional witness recovery. The implementation, resource bounds, separate subspace optimization and symbolic tests, and the remaining structural arguments in Sections 6–9 have their own proofs or audits. No analytic model of surfaces is required to run the Lean code.

Build from the repository root with `make lean`. To inspect the dependencies, run `cd formal && lake env lean MathResearch.lean`. The listed marked-edge results use only a subset of `propext`, `Classical.choice` and `Quot.sound`.
