import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antidiagonal X-rays and exposed permutation matrices
-/

namespace MathResearch.XRay

open Finset

/-- The first coordinate of an X-ray is indexed by zero. -/
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ}

def line (p : Perm n) (s : ℕ) := univ.filter (fun i => i.val + (p i).val = s)
def xray (p : Perm n) (s : ℕ) := (line p s).card

def run (p : Perm n) (s k : ℕ) := ∀ t < k, 0 < xray p (s+t)

open Classical in
noncomputable def degeneracy (p : Perm n) :=
  (univ.filter (fun q : Perm n => xray q = xray p)).card

theorem deg_one_iff (p : Perm n) :
    degeneracy p = 1 ↔ ∀ q : Perm n, xray q = xray p → q = p := by
  classical
  rw [degeneracy,card_eq_one]
  constructor
  · rintro ⟨x,h⟩ q e
    have hz : ∀ y : Perm n, xray y = xray p ↔ y = x := by
      intro y
      simpa using Finset.ext_iff.mp h y
    exact ((hz q).mp e).trans ((hz p).mp rfl).symm
  · intro h
    refine ⟨p,?_⟩
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨h q,fun e => congrArg xray e⟩

theorem xray_pos (p : Perm n) (s : ℕ) :
    0 < xray p s ↔ ∃ i, i.val + (p i).val = s := by
  simp [xray,line,card_pos,Finset.Nonempty]

/-- Reorganize a linear objective by antidiagonal. -/
theorem score (p : Perm n) (h : ℕ → ℤ) :
    ∑ i, h (i.val + (p i).val) = ∑ s ∈ range (2*n), (xray p s : ℤ) * h s := by
  let f (i : Fin n) := i.val + (p i).val
  have hf : Set.MapsTo f ↑(univ : Finset (Fin n)) ↑(range (2*n)) := by
    intro i _
    exact mem_range.mpr (by unfold f; omega)
  rw [← sum_fiberwise_of_maps_to hf]
  apply sum_congr rfl
  intro s _
  rw [← nsmul_eq_mul,xray,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  exact congrArg h (mem_filter.mp hi).2

/-- A certificate consists of weights on the indices and on the sums.
Every unused cell has strictly positive slack. -/
def exposes (p : Perm n) (w h : ℕ → ℤ) :=
  ∀ i j : Fin n, 0 ≤ w i + w j + h (i.val+j.val) ∧
    (w i + w j + h (i.val+j.val) = 0 ↔ p i = j)

theorem unique_of_exposes {p : Perm n} {w h : ℕ → ℤ} (cert : exposes p w h) :
    degeneracy p = 1 := by
  rw [deg_one_iff]
  intro q eq
  have z : ∑ i, (w i.val + w (p i).val + h (i.val + (p i).val)) = 0 :=
    sum_eq_zero (fun i _ => (cert i _).2.mpr rfl)
  have e : ∑ i, (w i.val + w (q i).val + h (i.val + (q i).val)) = 0 := by
    rw [sum_add_distrib,sum_add_distrib,score,Equiv.sum_comp p (fun i => w i.val)] at z
    rw [sum_add_distrib,sum_add_distrib,score,Equiv.sum_comp q (fun i => w i.val),eq]
    exact z
  have a := (sum_eq_zero_iff_of_nonneg (fun i _ => (cert i (q i)).1)).mp e
  exact Equiv.ext (fun i => ((cert i _).2.mp (a i (mem_univ _))).symm)

end MathResearch.XRay
