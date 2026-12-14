import MathResearch.Skolem.Classes

/-!
# Nordh's Conjecture 13 and its refinement by length set
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ} {D : Finset ℤ}

/-- The complete residue table for n-element subsets of [1, 2n-1]. -/
theorem residue (h : D ∈ sets n) :
    (bucket n D).card % 4 = if D = odds n then 1 else if D ∈ exceptional n then 2 else 0 := by
  by_cases e : D = odds n
  · simp [e,odd_count]
  rw [if_neg e,← ZMod.val_natCast]
  by_cases t : D ∈ exceptional n
  · rw [if_pos t,(exceptional_spec t).2.2]
    rfl
  · rw [if_neg t,remaining_zero h e t]
    rfl

/-- The number of sets yielding precisely two modulo four. -/
theorem refined_count (n : ℕ) :
    ((sets n).filter (fun D => (bucket n D).card % 4 = 2)).card = 2*n.choose 3 := by
  have e : (sets n).filter (fun D => (bucket n D).card % 4 = 2) = exceptional n := by
    ext D
    rw [mem_filter]
    constructor
    · rintro ⟨h,t⟩
      rw [residue h] at t
      split_ifs at t <;> first | assumption | contradiction
    · intro h
      obtain ⟨u,v,_⟩ := exceptional_spec h
      exact ⟨u,by rw [residue u,if_neg v,if_pos h]⟩
  rw [e,exceptional_card]

theorem total_mod (n : ℕ) : ((sequences n).card : ZMod 4) = 1 := by
  have no : odds n ∉ exceptional n := fun h => (exceptional_spec h).2.1 rfl
  have sub : insert (odds n) (exceptional n) ⊆ sets n := by
    intro D h
    rcases mem_insert.mp h with rfl|t
    · exact odds_mem _
    · exact (exceptional_spec t).1
  have hc (D : Finset ℤ) (h : D ∈ exceptional n) : ((bucket n D).card : ZMod 4) = 2 :=
    (exceptional_spec h).2.2
  rw [split_count,Nat.cast_sum,← sum_subset sub ?_,sum_insert no,odd_count,Nat.cast_one,
    sum_congr rfl hc,sum_const,exceptional_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  · have z : (2:ZMod 4)*2 = 0 := by decide +kernel
    rw [mul_right_comm,z,zero_mul,add_zero]
  · intro D h hd
    simp only [mem_insert,not_or] at hd
    exact remaining_zero h hd.1 hd.2

/-- The number of perfect Skolem-type sequences of order n is one modulo four. -/
theorem conjecture_13 (n : ℕ) : (sequences n).card % 4 = 1 := by
  rw [← ZMod.val_natCast,total_mod]
  rfl

theorem four_k_plus_one (n : ℕ) : ∃ k : ℕ, (sequences n).card = 4*k + 1 := by
  refine ⟨(sequences n).card / 4,?_⟩
  have e := Nat.mod_add_div (sequences n).card 4
  rw [conjecture_13] at e
  exact e.symm.trans (add_comm _ _)

end
end MathResearch.Skolem
