# Scope of the Lean proof

[Mathematical proof](proof.pdf) · [Reproduction](README.md#reproduce-the-check) · [Pinned Lean project](../formal/) · [Axiom report](../formal/MathResearch.lean)

The declarations below are in `MathResearch.Hooks`. The [project](../formal/) uses Lean 4.24.0 and a pinned mathlib. From the repository root, run

```sh
cd formal
lake build MathResearch.Hooks.Assembly MathResearch.Hooks.Small
```

## The one-based problem

[Pairs.lean](../formal/MathResearch/Hooks/Pairs.lean) defines `Realizable n m p q` by a list of pairs $(d,i)$ in descending order of $d$. The list of distances must be exactly $n,\ldots,1$ with $m$ deleted. The two vacancies $p,q$ and all endpoints $i,i+d$ must permute $1,\ldots,2n$. This includes the word with two zeros when $n=1$.

| Declaration | Statement checked by Lean |
| --- | --- |
| `necessary` | Summing the endpoints forces the parity condition at every order. |
| `test_iff` | The exhaustive boolean recursion precisely decides realizability. |
| [`small`](../formal/MathResearch/Hooks/Small.lean) | For $1\le n\le6$ the parity condition and exclusion of the listed triples and reversals are necessary and sufficient. All cases reduce in the kernel. |
| `obstruction` | The necessity of both tests holds without an upper bound on $n$. |
| `refutation` | The known Rosa exception $(2,2,2,3)$ contradicts the literal parity-only statement. |

## Unbounded constructions

- [Shift](../formal/MathResearch/Hooks/Shift.lean) describes two injective rank assignments $i+\delta_i,i-\delta_i$. [Steps](../formal/MathResearch/Hooks/Steps.lean) proves the three extensions used in the induction.
- [`Swing.criterion`](../formal/MathResearch/Hooks/Swing.lean) proves Lemma 1 for all $h\ge1,b\ge0$, including the sole obstruction $(3,1)$. It checks three small displacement lists and uses strong induction on $M=h+2b-1$. Injectivity into the prescribed sets suffices since both have size $M$.
- [`relay` and `avoids`](../formal/MathResearch/Hooks/Relay.lean) prove Lemma 2 and the modular test keeping its ranks intact.
- [`swing_pack` and `relay_pack`](../formal/MathResearch/Hooks/Placement.lean) place the pairs in the integer packing model for separated arms. [`Near.replace_left`](../formal/MathResearch/Near/Skip.lean) and [`Near.Strip.outer`](../formal/MathResearch/Near/Strip.lean) give the related single replacement and outer unit step of the companion proof.
- [`from_pack`](../formal/MathResearch/Hooks/Assembly.lean) proves that a packing of the required lengths in the allowed one-based positions gives a full realization. Counting shows no position can remain unused.

## Remaining computational argument

The [finite C++ checks](README.md#what-the-computer-proves) supply the words of orders 7–99 and verify the unbounded families for $n\ge100$. The classification at those orders relies on the mathematical argument and the C++ verifier. No Lean theorem here asserts that the entire certificate stream passes or proves the all-orders sufficiency result. The Lean proofs use no imported computational result from C++.
