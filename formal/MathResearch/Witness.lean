import MathResearch.Schedule
import MathResearch.SubsetCheck

/-!
# The 40-character witness

All positions are zero-based, as are the labels A = 0 through T = 19.
The word is ABCDEFGHIJKLMNOPDCQIGRSTLKBAPOSFEQJHTRNM.
-/

namespace MathResearch.Nesting

open Finset SubsetCheck

/-- Left endpoints in alphabetical order. -/
def left (x : Fin 20) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 23][x.val]!

/-- Right endpoints in the same order. -/
def right (x : Fin 20) : ℕ :=
  [27, 26, 17, 16, 32, 31, 20, 35, 19, 34, 25, 24, 39, 38, 29, 28, 33, 37, 30, 36][x.val]!

set_option maxHeartbeats 2000000 in
def witness : Word 20 where
  l := left
  r := right
  ordered := by decide +kernel
  bounded := by decide +kernel
  left_unique := by decide +kernel
  right_unique := by decide +kernel
  separate := by decide +kernel

/-- Retain ABCD and delete ABCDDCBA as a return. -/
theorem upper : witness.Reduces univ 17 := by
  let U : Finset (Fin 20) := {0, 1, 2, 3}
  have hu : witness.Block U U := by
    refine ⟨⟨0, by decide⟩, Subset.rfl, Or.inr ?_, fun _ _ _ hy _ => hy⟩
    decide +kernel
  have size : U.card = 4 := by decide
  simpa [size] using witness.finish hu (subset_univ U)

def alphabet : List (Fin 20) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem complete : ∀ x, x ∈ alphabet := by decide +kernel

variable {n b : ℕ} {w : Word n} {X : Finset (Fin n)} {t : Fin n → ℕ}

def inducedPath (v : Word n) := triple (fun x y z => decide (v.Path x y z))
def incompatible (v : Word n) := triple (fun x y z => decide (v.Conflict x y z))

theorem path_safe (h : w.Schedule X b t) (L : List (Fin n))
    (hm : ∀ x ∈ L, x ∈ X) : inducedPath w L = false :=
  triple_safe (fun _ xX _ yX _ zX => decide_eq_false (h.no_path xX yX zX)) L hm

theorem incompatible_safe (h : w.Schedule X b t) (hb : b ≤ 1)
    (L : List (Fin n)) (hm : ∀ x ∈ L, x ∈ X) : incompatible w L = false := by
  apply triple_safe (X := X) _ L hm
  intro x hx y hy z hz
  have l := h.bound x hx
  have m := h.bound y hy
  have r := h.bound z hz
  exact decide_eq_false (h.conflict hx hy hz (by omega) (by omega))

end MathResearch.Nesting
