import MathResearch.Arredondo
import MathResearch.EarlierWords

/-!
# The first failure of the 2014 conjecture

The sizes below count distinct letters. Each letter occurs exactly twice.
Use the exact indices of the three witnesses and restrict to the needed
number of letters. The cut argument supplies the matching lower bounds.
-/

namespace MathResearch.Nesting

/-- Twenty distinct letters, hence forty positions, are necessary and sufficient. -/
theorem minimum_seventeen : IsMinimum 17 20 := by
  refine ⟨⟨witness, index_seventeen⟩, ?_⟩
  rintro n ⟨_, h⟩
  exact h.sizes.2.2.2 (by decide)

theorem minimum_one : IsMinimum 1 1 := by
  constructor
  · obtain ⟨v, j, hv, _⟩ := four.restrict (show 1 ≤ 5 by decide)
    have : j = 1 := le_antisymm hv.le_size (hv.positive (by decide))
    exact ⟨v, this ▸ hv⟩
  · rintro n ⟨_, h⟩
    exact h.le_size

theorem minimum_two_four {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 4) : IsMinimum k (k + 1) := by
  constructor
  · obtain ⟨v, j, hv, ineq⟩ := four.restrict (show k + 1 ≤ 5 by omega)
    have := hv.sizes.2.1 (by omega)
    have e : j = k := by omega
    exact ⟨v, e ▸ hv⟩
  · rintro n ⟨_, h⟩
    exact h.sizes.2.1 lo

theorem minimum_five_nine {k : ℕ} (lo : 5 ≤ k) (hi : k ≤ 9) : IsMinimum k (k + 2) := by
  constructor
  · obtain ⟨v, j, hv, ineq⟩ := nine.restrict (show k + 2 ≤ 11 by omega)
    have := hv.sizes.2.2.1 (by omega)
    have e : j = k := by omega
    exact ⟨v, e ▸ hv⟩
  · rintro n ⟨_, h⟩
    exact h.sizes.2.2.1 lo

theorem minimum_ten_seventeen {k : ℕ} (lo : 10 ≤ k) (hi : k ≤ 17) :
    IsMinimum k (k + 3) := by
  constructor
  · obtain ⟨v, j, hv, ineq⟩ := index_seventeen.restrict (show k + 3 ≤ 20 by omega)
    have := hv.sizes.2.2.2 (by omega)
    have e : j = k := by omega
    exact ⟨v, e ▸ hv⟩
  · rintro n ⟨_, h⟩
    exact h.sizes.2.2.2 lo

theorem before_seventeen (k : ℕ) (pos : 0 < k) (hi : k < 17) :
    IsMinimum k (k + Nat.sqrt (k - 1)) := by
  by_cases h1 : k = 1
  · subst k
    simpa using minimum_one
  by_cases h4 : k ≤ 4
  · have l : 1 ≤ Nat.sqrt (k - 1) := Nat.le_sqrt.mpr (by omega)
    have u : Nat.sqrt (k - 1) < 2 := Nat.sqrt_lt.mpr (by omega)
    rw [show Nat.sqrt (k - 1) = 1 by omega]
    exact minimum_two_four (by omega) h4
  by_cases h9 : k ≤ 9
  · have l : 2 ≤ Nat.sqrt (k - 1) := Nat.le_sqrt.mpr (by omega)
    have u : Nat.sqrt (k - 1) < 3 := Nat.sqrt_lt.mpr (by omega)
    rw [show Nat.sqrt (k - 1) = 2 by omega]
    exact minimum_five_nine (by omega) h9
  have l : 3 ≤ Nat.sqrt (k - 1) := Nat.le_sqrt.mpr (by omega)
  have u : Nat.sqrt (k - 1) < 4 := Nat.sqrt_lt.mpr (by omega)
  rw [show Nat.sqrt (k - 1) = 3 by omega]
  exact minimum_ten_seventeen (by omega) (by omega)

/-- All earlier predictions hold, and the first incorrect minimum is
twenty letters in place of the predicted twenty-one. -/
theorem first_failure :
    (∀ k : ℕ, 0 < k → k < 17 → IsMinimum k (k + Nat.sqrt (k - 1))) ∧
    IsMinimum 17 20 ∧ ¬ IsMinimum 17 (17 + Nat.sqrt (17 - 1)) := by
  refine ⟨before_seventeen, minimum_seventeen, ?_⟩
  intro h
  have small := h.2 20 minimum_seventeen.1
  have lower : 4 ≤ Nat.sqrt (17 - 1) := Nat.le_sqrt.mpr (by decide)
  omega

end MathResearch.Nesting
