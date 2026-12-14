import MathResearch.Skolem.Laurent
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Consecutive columns and the nested pairing
-/

namespace MathResearch.Skolem

open Finset

noncomputable section

abbrev Pos (n : ℕ) := Fin (2*n)
abbrev Arrange (n : ℕ) := Equiv.Perm (Pos n)
variable {n : ℕ}

def left (i : Fin n) : Pos n := ⟨2*i.val,by omega⟩
def right (i : Fin n) : Pos n := ⟨2*i.val+1,by omega⟩

def blockEquiv (n : ℕ) : Fin n × Bool ≃ Pos n :=
  Equiv.ofBijective (fun x => if x.2 then left x.1 else right x.1) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ e
      cases a <;> cases b <;> simp [left,right,Fin.ext_iff] at * <;> omega
    · simp [Pos,mul_comm])

@[simp] theorem block_left (i : Fin n) : blockEquiv n (i,true) = left i := rfl
@[simp] theorem block_right (i : Fin n) : blockEquiv n (i,false) = right i := rfl

@[elab_as_elim] theorem pos_cases {p : Pos n → Prop}
    (hl : ∀ i, p (left i)) (hr : ∀ i, p (right i)) (k : Pos n) : p k := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (blockEquiv n).surjective k
  cases b
  · exact hr i
  · exact hl i

@[to_additive]
theorem prod_blocks {R : Type} [CommMonoid R] (f : Pos n → R) :
    ∏ i, f i = ∏ i, f (left i) * f (right i) := by
  rw [← Equiv.prod_comp (blockEquiv n) f,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,block_left,block_right]

def slot (k : Pos n) := ((blockEquiv n).symm k).1

@[simp] theorem slot_left (i : Fin n) : slot (left i) = i :=
  congrArg Prod.fst ((blockEquiv n).symm_apply_apply (i,true))
@[simp] theorem slot_right (i : Fin n) : slot (right i) = i :=
  congrArg Prod.fst ((blockEquiv n).symm_apply_apply (i,false))

def nested (n : ℕ) : Arrange n :=
  (blockEquiv n).symm.trans (Equiv.ofBijective
    (fun x : Fin n × Bool => if x.2 then (⟨n-1-x.1.val,by omega⟩ : Pos n)
     else ⟨n+x.1.val,by omega⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ e
      cases a <;> cases b <;> simp [Fin.ext_iff] at * <;> omega
    · simp [Pos,mul_comm]))

@[simp] theorem nested_left (i : Fin n) :
    (nested n (left i)).val = n-1-i.val := by
  rw [← block_left]
  simp only [nested,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.ofBijective_apply,
    if_true]
@[simp] theorem nested_right (i : Fin n) :
    (nested n (right i)).val = n+i.val := by
  rw [← block_right]
  simp only [nested,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.ofBijective_apply]
  rfl

def dist (σ : Arrange n) : Index n :=
  fun i => ((σ (right i)).val : ℤ) - (σ (left i)).val

def oddList (n : ℕ) : Index n := fun i => 2*(i.val:ℤ)+1

theorem dist_nested (n : ℕ) : dist (nested n) = oddList n := by
  funext i
  simp only [dist,nested_left,nested_right,oddList]
  omega

end
end MathResearch.Skolem
