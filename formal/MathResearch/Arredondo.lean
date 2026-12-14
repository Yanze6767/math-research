import MathResearch.ThreeRounds

/-!
# Disproof of Arredondo's minimum-length conjecture

The three finite checks below use kernel reduction. Their correctness for all
actual schedules follows from the general soundness lemma in SubsetCheck.
See the accompanying paper for a short hand proof and for the separate
claim that the predicted formula works at every smaller positive index.
-/

namespace MathResearch.Nesting

open Finset SubsetCheck

set_option maxHeartbeats 10000000

/-- No schedule of any length uses seven letters in rounds. -/
theorem no_seven : covers (inducedPath witness) 6 alphabet [] = true := by decide +kernel

/-- No single round can include five letters. -/
theorem no_five : covers (incompatible witness) 4 alphabet [] = true := by decide +kernel

/-- A schedule with at most two rounds cannot include six letters. -/
theorem no_six : covers twoRounds 5 alphabet [] = true := by decide +kernel

/-- The maximum possible number of letters saved by simultaneous rounds is three. -/
theorem savings {X : Finset (Fin 20)} {b : ℕ} {t : Fin 20 → ℕ}
    (h : witness.Schedule X b t) : X.card ≤ b + 3 := by
  by_cases h0 : b = 0
  · have e : X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := h.bound x hx
      omega
    simp [e]
  by_cases h1 : b ≤ 1
  · have := bound X (incompatible_safe h h1) complete no_five
    omega
  by_cases h2 : b ≤ 2
  · have := bound X (two_safe h h2) complete no_six
    omega
  have := bound X (path_safe h) complete no_seven
  omega

/-- Every reduction of the word costs at least seventeen steps. -/
theorem lower (j : ℕ) (hj : witness.Reduces univ j) : 17 ≤ j := by
  obtain ⟨X, b, _, _, sched, eq⟩ := hj.schedule
  have := savings sched
  simp only [card_univ, Fintype.card_fin] at eq
  omega

theorem index_seventeen : witness.HasIndex 17 := ⟨upper, lower⟩

/-- At index 17 the conjecture predicts 21 letters. The witness uses 20. -/
theorem refutation : ¬ Conjecture1 := by
  intro h
  have least := (h 17 (by decide)).2 20 ⟨witness, index_seventeen⟩
  have four : 4 ≤ Nat.sqrt (17 - 1) := Nat.le_sqrt.mpr (by decide)
  omega

end MathResearch.Nesting
