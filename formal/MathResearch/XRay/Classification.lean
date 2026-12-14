import MathResearch.XRay.Exhaust
import MathResearch.XRay.Nine

/-!
# Minimal order and classification of the smallest counterexamples
-/

namespace MathResearch.XRay

open Finset

open Small

theorem from_list {p q : Perm 9} {L : List (Entry 9)}
    (rows : (L.map Prod.fst).Perm (List.finRange 9))
    (agree : ∀ z ∈ L, p z.1 = z.2)
    (good : matchesAll q L = true) : p = q := by
  apply Equiv.ext
  intro i
  obtain ⟨z,hz,e⟩ := List.mem_map.mp (rows.mem_iff.mpr (List.mem_finRange i))
  rw [← e,agree z hz]
  exact (beq_iff_eq.mp (List.all_eq_true.mp good _ hz)).symm

theorem classification (p : Perm 9) :
    (degeneracy p = 1 ∧ ∃ s, run p s 3) ↔ p = perm 2 ∨ p = turn (perm 2) := by
  constructor
  · rintro ⟨one,s,has⟩
    obtain ⟨L,rows,agree,ok⟩ := checked one has nine
    exact (Bool.or_eq_true_iff.mp ok).imp (from_list rows agree) (from_list rows agree)
  · rintro (rfl|rfl)
    · exact ⟨counterexample.1,10,counterexample.2⟩
    · exact ⟨other.1,4,other.2⟩

theorem first_order : IsLeast {n : ℕ | ∃ p : Perm n, degeneracy p = 1 ∧ ∃ s, run p s 3} 9 :=
  ⟨⟨perm 2,counterexample.1,10,counterexample.2⟩,
   fun _ ⟨_,h,_,hr⟩ => least h hr⟩

end MathResearch.XRay
