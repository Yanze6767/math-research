import MathResearch.Skolem.Wave

/-!
# The two possible choices of the smaller omitted index
-/

namespace MathResearch.Skolem.Wave

open Finset

/-- With indices starting at one, omit positions b-j+i and this one. -/
def fold (t i : ℤ) := if i < t then t-i else i+1-t

theorem fold_bounds {t i : ℤ} (ht : 0 < t) (hi : 0 < i) :
    0 < fold t i ∧ fold t i < t+i := by
  unfold fold
  split <;> omega

theorem pulse_high {i x : ℤ} (hi : 0 < i) (hx : i < x) : pulse x i = 0 := by
  simp [pulse,hit,show i ≠ x by omega,show i ≠ -x by omega]

theorem pulse_pos {i x : ℤ} (hi : 0 < i) (hx : 0 < x) : pulse x i = hit i x := by
  simp [pulse,hit,show i ≠ -x by omega]

theorem read {a b i j : ℤ} (ha : 0 < a) (hab : a < b) (hi : 0 < i) (hij : i < j) :
    solution a b i j =
      if j < b then hit a (b-j+i) + hit a (fold (b-j) i) else 0 := by
  by_cases e : j < b
  · rw [if_pos e,solution,front,front,if_pos e,travel,pulse_pos hi (by omega)]
    have h : pulse (a-(b-j)) i = hit a (b-j+i) + hit a (b-j-i) := by
      simp only [pulse,hit,show i = a-(b-j) ↔ a = b-j+i by omega,
        show i = -(a-(b-j)) ↔ a = b-j-i by omega]
    rw [h]
    have dd : hit i (a+(b-j)-1) = hit a (i+1-(b-j)) := by
      simp only [hit,show i = a+(b-j)-1 ↔ a = i+1-(b-j) by omega]
    rw [dd]
    have f : (if j < a then travel b (a-j) i else 0) = 0 := by
      split
      · rw [travel,pulse_high hi (by omega),pulse_high hi (by omega),zero_add]
      · rfl
    rw [f,add_zero]
    unfold fold
    split
    · simp [hit,show a ≠ i+1-(b-j) by omega]
    · simp [hit,show a ≠ b-j-i by omega,add_comm]
  · simp [solution,front,e,show ¬j < a by omega]

theorem read_iff {a b i j : ℤ} (ha : 0 < a) (hab : a < b) (hi : 0 < i) (hij : i < j) :
    solution a b i j = 1 ↔ j < b ∧ (a = b-j+i ∨ a = fold (b-j) i) := by
  rw [read ha hab hi hij]
  by_cases e : j < b
  · have lt := (fold_bounds (show 0 < b-j by omega) hi).2
    by_cases h : a = b-j+i
    · simp [hit,e,h,lt.ne']
    · simp [hit,e,h]
  · simp [e]

end MathResearch.Skolem.Wave
