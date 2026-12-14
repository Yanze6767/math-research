# Lean verification of gapped pattern distance

[Proof](proof.pdf) · [Mathematical overview](README.md) · [Lean sources](../formal/MathResearch/Distance/) · [Project setup](../formal/) · [Axiom report](../formal/MathResearch.lean)

## Exact repeat distance

The declarations below are in `MathResearch.Distance`. The alphabet is an arbitrary Lean type with decidable equality. A word is a list of letters. No cardinality or multiplicity hypothesis is needed.

- [Moves.lean](../formal/MathResearch/Distance/Moves.lean) defines `Delete` by the two factorizations $L X M X R$ and $L M R$ with $X$ nonempty. `Adj` allows either direction. `Walk k u v` uses exactly $k$ genuine moves. `Within k u v` allows any number at most $k$. The equivalence `step_iff` justifies padding.
- [Equation.lean](../formal/MathResearch/Distance/Equation.lean) separates constants, variables and a marker. The marker evaluates to `none` and every letter of a variable's image to `some a`. The marker can never be absorbed by a variable.
- [Rules.lean](../formal/MathResearch/Distance/Rules.lean) proves that solutions lift backwards through Nielsen transformations and that no token frequency increases in a quadratic equation. [Progress.lean](../formal/MathResearch/Distance/Progress.lean) shows that any solution to a nonempty quadratic equation permits a branch decreasing the token count plus the total length of the two evaluated terms.
- [Search.lean](../formal/MathResearch/Distance/Search.lean) bounds the number of states by counting pairs of terms. A search only excludes its ancestors. For completeness it suffices to follow minimum-cost solutions, so a state can never be needed twice on that branch. `decideEqn_iff` proves the decision procedure correct for every quadratic input.
- [Encode.lean](../formal/MathResearch/Distance/Encode.lean) proves that equations separated by markers match independently and that every move variable occurs exactly twice. `test_iff` states that the procedure accepts budget $k$ exactly when `Within k u v` holds.
- [Distance.lean](../formal/MathResearch/Distance/Distance.lean) proves the parity criterion, the path length limit and the correctness of both outputs. `distance_none` characterizes infinite distance and `distance_min` characterizes every finite output. Their combined statement is

```lean
theorem conjecture_2_2_9 (u v : List α) :
    match distance u v with
    | none => ¬ ∃ n, Walk n u v
    | some k => Walk k u v ∧ ∀ j, Walk j u v → k ≤ j
```

The proof uses a finite search. The function `distance` takes only the endpoints. It needs no bound supplied by the caller, no satisfiability oracle and no list of intermediate words. The [Python program](solver.py) is a separate implementation that returns witnesses. It merges states and places insertions before deletions. The Lean version instead enumerates every orientation.

## Arbitrary pattern families

In `MathResearch.Distance.Pattern`, each signed occurrence is a number and a Boolean reversal flag. A family is a predicate on lists of such occurrences. The implementation ignores empty patterns and assumes the presence of at least one nonempty pattern for the gcd classification. No decision procedure for family membership is assumed.

| Source | Main declarations |
| --- | --- |
| [Pattern.lean](../formal/MathResearch/Distance/Pattern.lean) | `Cut` specifies all gaps. `modulus_exists` generates the gcd by nonnegative subtraction. `Reach.congruent` proves necessity. |
| [Batch.lean](../formal/MathResearch/Distance/Batch.lean) | `two_cuts` realizes any batch of one multiplicity by two deletions from a common source. `batch` extends it to every generated size. |
| [Components.lean](../formal/MathResearch/Distance/Components.lean) | `components` and `component_of_empty` prove sufficiency. The code uses $g-1$ copies of the first endpoint as filler. The manuscript uses shorter filler for its complexity estimate. |
| [Confluence.lean](../formal/MathResearch/Distance/Confluence.lean) | `confluence_iff` proves the exact length criterion under the thesis definition on nonempty alphabets. |
| [Cardinality.lean](../formal/MathResearch/Distance/Cardinality.lean) | `residueEquiv` identifies components over a finite alphabet with vectors of residues. `class_count` gives the exact cardinality and `infinite_classes` treats infinite alphabets when $g>1$. |
| [Repeat.lean](../formal/MathResearch/Distance/Repeat.lean) | `drop_repeat` identifies the two models on a single move. `infinite_repeat` gives a confluent family with infinitely many components. |

The Lean development covers Theorems 1–3. It does not certify the Python implementation, the PSPACE bound, the halting reduction, or the strict and literal variants.

## Rebuild and evaluate

Run `make lean` from the repository root. After that, the following file can be checked with `lake env lean` in the [formal project](../formal/).

```lean
import MathResearch.Distance.Repeat
open MathResearch.Distance

#print axioms conjecture_2_2_9
#print axioms Pattern.components
#print axioms Pattern.confluence_iff

#eval distance "ab".toList "ba".toList      -- some 2
#eval distance "abcabd".toList "cd".toList  -- some 1
#eval distance "abc".toList "cba".toList    -- some 2
#eval distance "".toList "aaa".toList       -- none
#eval distance "aa".toList "aa".toList      -- some 0
#eval distance "aabb".toList "".toList      -- some 2
```
