# Formal verification of Nordh's Conjecture 13

[Statement and proof](README.md) · [Manuscript](proof.pdf) · [All 19 modules](../formal/MathResearch/Skolem/) · [Top-level theorems](../formal/MathResearch/Skolem/Nordh.lean) · [Lean project](../formal/)

The target is the count of perfect Skolem-type sequences over ordinary sets in [Nordh, 2005, pp. 7–9](https://arxiv.org/pdf/math/0506155v1#page=7). The proof covers every natural number $n$, with one empty word at zero.

## What Lean counts

In [Words.lean](../formal/MathResearch/Skolem/Words.lean), `Pos n` is `Fin (2*n)` and `Word n` is a function from positions to positions. The codomain can represent every possible distance. `atPos` reads the letter as an integer, so subtraction below is signed.

```lean
def occurs (w : Word n) (x : ℤ) (a b : Pos n) : Prop :=
  a < b ∧ (b.val:ℤ) - a.val = x ∧ ∀ k, atPos w k = x ↔ k = a ∨ k = b

def Perfect (w : Word n) : Prop := ∀ x ∈ letters w, ∃ a b, occurs w x a b
```

`letters w` is the image of the whole domain. Hence zero cannot occur and every used letter appears exactly twice. The theorem `order` derives that the image has cardinality $n$. The finite set `sequences n` filters all words by `Perfect`. There is no quotient by reversal. The filter `bucket n D` further requires the image to be exactly $D$.

## Conclusions

In the namespace `MathResearch.Skolem` the declarations in [Nordh.lean](../formal/MathResearch/Skolem/Nordh.lean) include

```lean
theorem conjecture_13 (n : ℕ) : (sequences n).card % 4 = 1

theorem four_k_plus_one (n : ℕ) : ∃ k : ℕ, (sequences n).card = 4*k + 1

theorem refined_count (n : ℕ) :
    ((sets n).filter (fun D => (bucket n D).card % 4 = 2)).card = 2*n.choose 3
```

The theorem `residue` gives the remainder of every bucket. The predicate `D ∈ sets n` means that $D$ consists of $n$ distinct integers in $[1,2n-1]$. The finite set `exceptional n` is defined by the explicit two-choice rule. Its definition makes no reference to the number of words.

## Proof map

| Step | Sources | What is verified |
| --- | --- | --- |
| Words and assignments | [Words](../formal/MathResearch/Skolem/Words.lean), [Positions](../formal/MathResearch/Skolem/Positions.lean), [Bijection](../formal/MathResearch/Skolem/Bijection.lean) | `bucket_eq` identifies a bucket with permutations of row indices for any ordering of the distance set. |
| Signed coefficients | [Laurent](../formal/MathResearch/Skolem/Laurent.lean), [Product](../formal/MathResearch/Skolem/Product.lean), [Mirror](../formal/MathResearch/Skolem/Mirror.lean), [Paired](../formal/MathResearch/Skolem/Paired.lean) | Integral Laurent polynomials use `AddMonoidAlgebra ℤ (Fin n → ℤ)`. `count_mod` uses a sign-preserving involution on assignments with an even distance. |
| Parity | [Expansion](../formal/MathResearch/Skolem/Expansion.lean), [Parity](../formal/MathResearch/Skolem/Parity.lean) | `first_order` retains a remainder divisible by four. `not_two` and `two` select the only possible nonzero correction. |
| Odd powers | [Odd](../formal/MathResearch/Skolem/Odd.lean), [Minor](../formal/MathResearch/Skolem/Minor.lean) | `full_det` changes the polynomial basis. `minor` identifies the two permutations left by the prescribed positive odd powers. |
| Difference equation | [Wave](../formal/MathResearch/Skolem/Wave.lean), [Two](../formal/MathResearch/Skolem/Two.lean), [Slice](../formal/MathResearch/Skolem/Slice.lean) | `determined` identifies the coefficient function using its finite support. `Wave.read_iff` proves the tests for the smaller omitted index. |
| Sets | [Special](../formal/MathResearch/Skolem/Special.lean), [Sets](../formal/MathResearch/Skolem/Sets.lean) | `two_lengths` gives the residue for two replacements. `nested_unique` proves uniqueness for all odds by an invariant sum of squares. `as_special` proves that the parametrization covers all two-even sets. |
| Total | [Triples](../formal/MathResearch/Skolem/Triples.lean), [Classes](../formal/MathResearch/Skolem/Classes.lean), [Nordh](../formal/MathResearch/Skolem/Nordh.lean) | `choices_card` gives two possibilities. `encode_inj` rules out collisions. The final sum runs over all sets, including unrealized ones. |

The manuscript uses one-based labels $a,b$. Lean uses slots `r s : Fin n`, with `label r = r.val + 1`. The even lengths in `special r s i j` are $2i,2j$. The recurrence uses all integer coordinates during its derivation and restricts to $0<i<j$ when reading the answer.

## Build and audit

From the repository root with Elan available, build the single note and print its main axiom dependencies.

```sh
cd formal
lake build MathResearch.Skolem.Nordh
printf '%s\n' 'import MathResearch.Skolem.Nordh' \
  '#print axioms MathResearch.Skolem.conjecture_13' \
  '#print axioms MathResearch.Skolem.refined_count' \
  '#print axioms MathResearch.Skolem.residue' | lake env lean --stdin
```

The expected axiom list for each is `[propext, Classical.choice, Quot.sound]`. The [full report](../formal/MathResearch.lean) also checks intermediate results. The project pins Lean and mathlib to 4.24.0. In particular, [Mathlib.LinearAlgebra.Vandermonde](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/LinearAlgebra/Vandermonde.lean) supplies `Matrix.det_vandermonde` and `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`.

The kernel checks the stated propositions. Agreement with the intended historical question and the literature review remain matters for readers to assess. The proof does not invoke the C++ checks or assume Nordh's conjectures on realizability.
