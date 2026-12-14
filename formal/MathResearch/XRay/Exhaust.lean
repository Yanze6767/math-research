import MathResearch.XRay.Check

/-!
# Kernel computations up to order nine
-/

namespace MathResearch.XRay.Small

open Finset

def small (n : ℕ) := branch (fun _ => false) n (List.finRange n) []

theorem small_0 : small 0 = true := by decide +kernel
theorem small_1 : small 1 = true := by decide +kernel
theorem small_2 : small 2 = true := by decide +kernel
theorem small_3 : small 3 = true := by decide +kernel
theorem small_4 : small 4 = true := by decide +kernel
theorem small_5 : small 5 = true := by decide +kernel
theorem small_6 : small 6 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem small_7 : small 7 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
theorem small_8 : small 8 = true := by decide +kernel

theorem up_to_eight {n : ℕ} (lt : n < 9) : small n = true := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact small_0
  · exact small_1
  · exact small_2
  · exact small_3
  · exact small_4
  · exact small_5
  · exact small_6
  · exact small_7
  · exact small_8

end MathResearch.XRay.Small

namespace MathResearch.XRay

theorem least {n : ℕ} {p : Perm n} {s : ℕ} (one : degeneracy p = 1) (has : run p s 3) :
    9 ≤ n := by
  by_contra! lt
  obtain ⟨_,_,_,bad⟩ := Small.checked one has (allowed := fun _ => false) (Small.up_to_eight lt)
  contradiction

end MathResearch.XRay
