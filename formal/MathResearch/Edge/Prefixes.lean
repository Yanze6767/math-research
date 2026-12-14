import MathResearch.Edge.Weights

/-!
# Subspaces contributed by partial choices of rows
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [DecidableEq V]
variable (p : ι → Bool → V) (A : Finset ι) (s : Mask ι)

def portion (z : ι → Bit) := ∑ i ∈ A, times (z i) (p i (s i))

def stage : Finset V := univ.image (portion p A s)

theorem stage_full : stage p univ s = space (chooseRow p s) := rfl

theorem stage_zero : stage p ∅ s = {0} := by
  ext x
  simp [stage,portion,eq_comm]

omit [Fintype ι] [DecidableEq V] in
theorem portion_update {i : ι} (hi : i ∉ A) (z : ι → Bit) (b : Bit) :
    portion p A s (Function.update z i b) = portion p A s z := by
  refine sum_congr rfl fun j hj => ?_
  have ne : j ≠ i := by rintro rfl;contradiction
  rw [Function.update_of_ne ne]

theorem stage_insert {i : ι} (hi : i ∉ A) :
    stage p (insert i A) s = plus (stage p A s) (p i (s i)) := by
  have grow (z : ι → Bit) : portion p (insert i A) s z =
      times (z i) (p i (s i)) + portion p A s z := sum_insert hi
  ext x
  simp only [stage,plus,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨z,rfl⟩
    by_cases hz : z i = 0
    · exact Or.inl ⟨z,by simp [grow,times,hz]⟩
    · exact Or.inr ⟨_,⟨z,rfl⟩,by simp [grow,times,hz]⟩
  · rintro (⟨z,rfl⟩|⟨_,⟨z,rfl⟩,rfl⟩)
    · exact ⟨Function.update z i 0,by rw [grow,portion_update _ _ _ hi];simp [times]⟩
    · exact ⟨Function.update z i 1,by rw [grow,portion_update _ _ _ hi];simp [times]⟩

def flip (i : ι) : Mask ι ≃ Mask ι where
  toFun u j := if j = i then !u j else u j
  invFun u j := if j = i then !u j else u j
  left_inv u := by funext j;by_cases h : j = i <;> simp [h]
  right_inv u := by funext j;by_cases h : j = i <;> simp [h]

theorem stage_flip {i : ι} (hi : i ∉ A) :
    stage p A (flip i s) = stage p A s := by
  have e : portion p A (flip i s) = portion p A s := by
    funext z
    refine sum_congr rfl fun j hj => ?_
    have ne : j ≠ i := by rintro rfl;contradiction
    simp [flip,ne]
  rw [stage,stage,e]

theorem doubled_step {i : ι} (hi : i ∉ A) (f : Finset V → ℕ) :
    (∑ u : Mask ι, (f (plus (stage p A u) (p i false)) + f (plus (stage p A u) (p i true)))) =
    (∑ u : Mask ι, f (stage p (insert i A) u)) * 2 := by
  let g := fun u => f (stage p (insert i A) u)
  have eq : ∑ u, g (flip i u) = ∑ u, g u :=
    Fintype.sum_equiv (flip i) _ _ (fun _ => rfl)
  rw [mul_two]
  change _ = ∑ u, g u + ∑ u, g u
  nth_rw 2 [← eq]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [g,stage_insert _ _ _ hi,stage_flip _ _ _ hi]
  have a : flip i u i = !u i := by simp [flip]
  rw [a]
  cases u i <;> simp [add_comm]

end MathResearch.Rigid.Edge
