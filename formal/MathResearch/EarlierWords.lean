import MathResearch.ThreeRounds
import MathResearch.Restrictions

/-!
# The two earlier witnesses

The words below are from Ryan C. Arredondo's 2014 thesis,
*Properties of Graphs Used to Model DNA Recombination*, pp. 42–43.
Keep alphabetical labels and number positions from zero, just as for
the size-twenty witness. The smaller computations use the same sound
subset check and the same times extracted from arbitrary reductions.
-/

namespace MathResearch.Nesting

open Finset SubsetCheck

/-- The size-five example ABCDBEDAEC. -/
def five : Word 5 where
  l := fun i => [0, 1, 2, 3, 5][i.val]!
  r := fun i => [7, 4, 9, 6, 8][i.val]!
  ordered := by decide +kernel
  bounded := by decide +kernel
  left_unique := by decide +kernel
  right_unique := by decide +kernel
  separate := by decide +kernel

/-- The size-eleven example ABCDEFGHICJFBKIEAJHDKG. -/
def eleven : Word 11 where
  l := fun i => [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13][i.val]!
  r := fun i => [16, 12, 9, 19, 15, 11, 21, 18, 14, 17, 20][i.val]!
  ordered := by decide +kernel
  bounded := by decide +kernel
  left_unique := by decide +kernel
  right_unique := by decide +kernel
  separate := by decide +kernel

private def letters₅ : List (Fin 5) := [0, 1, 2, 3, 4]
private def letters₁₁ : List (Fin 11) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem four : five.HasIndex 4 := by
  constructor
  · let U : Finset (Fin 5) := {0, 1}
    have hu : five.Block U U := by
      refine ⟨⟨0, by decide⟩, Subset.rfl, Or.inr ?_, fun _ _ _ hy _ => hy⟩
      decide +kernel
    have size : U.card = 2 := by decide
    simpa [size] using five.finish hu (subset_univ U)
  · intro j hj
    obtain ⟨X, b, t, _, h, eq⟩ := hj.schedule
    simp only [card_univ, Fintype.card_fin] at eq
    have full : ∀ i, i ∈ letters₅ := by decide +kernel
    by_cases hb : b = 0
    · have e : X = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := h.bound i hi
        omega
      simp [e] at eq
      omega
    by_cases h1 : b ≤ 1
    · have one : X.card ≤ 2 := bound X (incompatible_safe h h1) full (by decide +kernel)
      omega
    have total : X.card ≤ 3 := bound X (path_safe h) full (by decide +kernel)
    omega

set_option synthInstance.maxSize 512 in
/-- The three sets underlying ABCFCFBKAK, ADEFIFIEAD and DGHIJIJHDG. -/
private def needThree (L : List (Fin 11)) : Bool :=
  decide ((0 ∈ L ∧ 10 ∈ L ∧ 1 ∈ L ∧ 2 ∈ L ∧ 5 ∈ L) ∨
    (0 ∈ L ∧ 3 ∈ L ∧ 4 ∈ L ∧ 5 ∈ L ∧ 8 ∈ L) ∨
    (3 ∈ L ∧ 6 ∈ L ∧ 7 ∈ L ∧ 8 ∈ L ∧ 9 ∈ L))

private def rejectTwo (L : List (Fin 11)) := inducedPath eleven L || needThree L

private theorem rejectTwo_safe {X : Finset (Fin 11)} {b : ℕ} {t : Fin 11 → ℕ}
    (h : eleven.Schedule X b t) (hb : b ≤ 2) (L : List (Fin 11))
    (hm : ∀ x ∈ L, x ∈ X) : rejectTwo L = false := by
  rw [rejectTwo, path_safe h L hm, Bool.false_or, needThree, decide_eq_false_iff_not]
  intro e
  suffices 3 ≤ b by omega
  rcases e with ⟨a,b',c,d,e⟩ | ⟨a,b',c,d,e⟩ | ⟨a,b',c,d,e⟩ <;>
    refine force_three h (hm _ a) (hm _ b') (hm _ c) (hm _ d) (hm _ e) ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem nine : eleven.HasIndex 9 := by
  constructor
  · let U : Finset (Fin 11) := {0, 1, 2}
    have hu : eleven.Block U U := by
      refine ⟨⟨0, by decide⟩, Subset.rfl, Or.inr ?_, fun _ _ _ hy _ => hy⟩
      decide +kernel
    have size : U.card = 3 := by decide
    simpa [size] using eleven.finish hu (subset_univ U)
  · intro j hj
    obtain ⟨X, b, t, _, h, eq⟩ := hj.schedule
    simp only [card_univ, Fintype.card_fin] at eq
    have full : ∀ i, i ∈ letters₁₁ := by decide +kernel
    by_cases hb : b = 0
    · have e : X = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := h.bound i hi
        omega
      simp [e] at eq
      omega
    by_cases h1 : b ≤ 1
    · have one : X.card ≤ 3 := bound X (incompatible_safe h h1) full (by decide +kernel)
      omega
    by_cases h2 : b ≤ 2
    · have two : X.card ≤ 4 := bound X (rejectTwo_safe h h2) full (by decide +kernel)
      omega
    have total : X.card ≤ 5 := bound X (path_safe h) full (by decide +kernel)
    omega

end MathResearch.Nesting
