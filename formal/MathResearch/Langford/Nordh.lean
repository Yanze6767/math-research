import MathResearch.Langford.All
import MathResearch.Langford.Necessary

/-!
# The existence problem for near-Langford sequences of arbitrary defect
-/

namespace MathResearch.Langford

open Skolem Finset

/-- An explicit residue test and the three possible size ranges.
Offsets zero and n are allowed. -/
theorem criterion {a n r : ℕ} (ha : 0 < a) (hn : 0 < n) (hr : r ≤ n) :
    existsWord a n r ↔ parity a n r ∧ density a n r := by
  refine ⟨necessary hn hr,fun h => read_word ha hr ?_⟩
  exact sufficient region0 region1 region2 region3 ha hn hr h.1 h.2

/-- Only the total sum is needed for the density test in this family. -/
theorem sum_tests {a n r : ℕ} (ha : 0 < a) (hn : 0 < n) (hr : r ≤ n) :
    existsWord a n r ↔
      (∑ i ∈ lengths a n r, i)%2 = (n:ℤ)%2 ∧
      (∑ i ∈ lengths a n r, i) ≤ (n:ℤ)*n := by
  rw [criterion ha hn hr,parity_iff hr,density_iff hn hr]

/-- The question just before Theorem 28 of Nordh, arXiv:math/0506155v1.
The omitted distance m lies strictly inside the original interval. -/
theorem near_langford {a m b : ℕ} (ha : 0 < a) (ham : a < m) (hmb : m < b) :
    let D := (Icc (a:ℤ) (b:ℤ)).erase (m:ℤ)
    let n := b-a
    (∃ w : Word n, Perfect w ∧ letters w = D) ↔
      (∑ i ∈ D, i)%2 = (n:ℤ)%2 ∧ (∑ i ∈ D, i) ≤ (n:ℤ)*n := by
  have eq : (Icc (a:ℤ) (b:ℤ)).erase (m:ℤ) = lengths a (b-a) (m-a) := by
    rw [lengths,show (a:ℤ)+↑(b-a) = (b:ℤ) by omega,show (a:ℤ)+↑(m-a) = (m:ℤ) by omega]
  dsimp only
  rw [eq]
  exact sum_tests ha (by omega) (by omega)

end MathResearch.Langford
