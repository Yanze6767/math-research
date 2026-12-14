import MathResearch.XRay.Unbounded

/-!
# Reversal of an X-ray by a half turn
-/

namespace MathResearch.XRay

open Finset

variable {n : ℕ}

def turn (p : Perm n) : Perm n := (Fin.revPerm.trans p).trans Fin.revPerm

@[simp] theorem turn_apply (p : Perm n) (i : Fin n) :
    turn p i = (p i.rev).rev := rfl

@[simp] theorem turn_turn (p : Perm n) : turn (turn p) = p := by
  ext
  simp

theorem turned (p : Perm n) {s : ℕ} (hs : s ≤ 2*n-2) :
    xray (turn p) s = xray p (2*n-2-s) := by
  apply card_bij (fun i _ => i.rev)
  · intro i hi
    have h := (mem_filter.mp hi).2
    rw [turn_apply,Fin.val_rev] at h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Fin.val_rev]
    omega
  · exact fun _ _ _ _ h => Fin.rev_involutive.injective h
  · intro j hj
    have h := (mem_filter.mp hj).2
    refine ⟨j.rev,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.rev_rev _⟩
    rw [turn_apply,Fin.rev_rev,Fin.val_rev,Fin.val_rev]
    omega

theorem turn_congr {p q : Perm n} (eq : xray p = xray q) :
    xray (turn p) = xray (turn q) := by
  funext s
  by_cases b : s ≤ 2*n-2
  · rw [turned p b,turned q b,eq]
  have z (a : Perm n) : xray a s = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [xray_pos]
    rintro ⟨i,hi⟩
    omega
  rw [z,z]

theorem turn_unique {p : Perm n} (one : degeneracy p = 1) : degeneracy (turn p) = 1 := by
  rw [deg_one_iff]
  intro q h
  have e := turn_congr h
  rw [turn_turn] at e
  have f := congrArg turn ((deg_one_iff p).mp one _ e)
  rwa [turn_turn] at f

theorem turned_two :
    List.ofFn (fun i : Board 2 => (turn (perm 2) i).val + 1) = [7,5,3,9,2,8,1,6,4] := by
  decide +kernel

theorem other : degeneracy (turn (perm 2)) = 1 ∧ run (turn (perm 2)) 4 3 := by
  refine ⟨turn_unique (unique 2),fun t ht => ?_⟩
  rw [turned _ (by omega),support_iff]
  omega

theorem distinct : perm 2 ≠ turn (perm 2) := by
  intro eq
  have e : (perm 2) 0 ≠ turn (perm 2) 0 := by decide +kernel
  exact e (congrArg (fun p : Perm 9 => p 0) eq)

end MathResearch.XRay
