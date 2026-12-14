import MathResearch.Skolem.Positions

/-!
# Reflection preserves the permutation sign
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

def arrangements (d : Index n) : Finset (Arrange n) := univ.filter (fun σ => dist σ = d)

@[simp] theorem mem_arrangements (d : Index n) (σ : Arrange n) :
    σ ∈ arrangements d ↔ dist σ = d := by simp [arrangements]

def swapColumns (n : ℕ) : Arrange n := (nested n)⁻¹ * Fin.revPerm * nested n

theorem rev_nested_left (i : Fin n) :
    Fin.revPerm (nested n (left i)) = nested n (right i) := by
  apply Fin.ext
  change (nested n (left i)).rev.val = _
  rw [Fin.val_rev,nested_left,nested_right]
  omega

theorem rev_nested_right (i : Fin n) :
    Fin.revPerm (nested n (right i)) = nested n (left i) := by
  apply Fin.ext
  change (nested n (right i)).rev.val = _
  rw [Fin.val_rev,nested_left,nested_right]
  omega

@[simp] theorem swap_left (i : Fin n) : swapColumns n (left i) = right i := by
  simp only [swapColumns,Equiv.Perm.mul_apply,rev_nested_left,Equiv.Perm.inv_apply_self]
@[simp] theorem swap_right (i : Fin n) : swapColumns n (right i) = left i := by
  simp only [swapColumns,Equiv.Perm.mul_apply,rev_nested_right,Equiv.Perm.inv_apply_self]

def mirror (σ : Arrange n) : Arrange n := Fin.revPerm * σ * swapColumns n

@[simp] theorem mirror_left (σ : Arrange n) (i : Fin n) :
    mirror σ (left i) = (σ (right i)).rev := by
  simp only [mirror,Equiv.Perm.mul_apply,swap_left]
  rfl
@[simp] theorem mirror_right (σ : Arrange n) (i : Fin n) :
    mirror σ (right i) = (σ (left i)).rev := by
  simp only [mirror,Equiv.Perm.mul_apply,swap_right]
  rfl

@[simp] theorem mirror_twice (σ : Arrange n) : mirror (mirror σ) = σ := by
  ext k
  cases k using pos_cases <;> simp

@[simp] theorem dist_mirror (σ : Arrange n) : dist (mirror σ) = dist σ := by
  funext i
  simp only [dist,mirror_left,mirror_right,Fin.val_rev]
  omega

@[simp] theorem sign_mirror (σ : Arrange n) :
    Equiv.Perm.sign (mirror σ) = Equiv.Perm.sign σ := by
  have h : Equiv.Perm.sign (swapColumns n) = Equiv.Perm.sign (Fin.revPerm (n := 2*n)) := by
    rw [swapColumns,map_mul,map_mul,map_inv,mul_comm (_⁻¹),mul_assoc,inv_mul_cancel,mul_one]
  rw [mirror,map_mul,map_mul,h,mul_comm _ (Equiv.Perm.sign σ),mul_assoc,Int.units_mul_self,mul_one]

def hasEven (d : Index n) : Prop := ∃ i, d i % 2 = 0

theorem mirror_ne {σ : Arrange n} (h : hasEven (dist σ)) : mirror σ ≠ σ := by
  obtain ⟨i,hi⟩ := h
  intro e
  have eq := congrArg Fin.val (congrArg (fun p : Arrange n => p (left i)) e)
  dsimp only at eq
  rw [mirror_left,Fin.val_rev] at eq
  unfold dist at hi
  omega

theorem unsigned {d : Index n} (h : hasEven d) :
    (∑ σ ∈ arrangements d, ((Equiv.Perm.sign σ : ℤ) : ZMod 4)) =
      ((arrangements d).card : ZMod 4) := by
  have z : (∑ σ ∈ arrangements d, (((Equiv.Perm.sign σ : ℤ) : ZMod 4) - 1)) = 0 := by
    refine sum_involution (fun σ _ => mirror σ) ?_ ?_ ?_ ?_
    · intro σ _
      simp only [sign_mirror]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> decide +kernel
    · intro σ hσ _
      exact mirror_ne (by rw [(mem_arrangements _ _).mp hσ]; exact h)
    · intro σ hσ
      simpa using hσ
    · intro σ _
      exact mirror_twice σ
  simpa [sum_sub_distrib,sub_eq_zero] using z

end
end MathResearch.Skolem
