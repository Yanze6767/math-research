import MathResearch.Insertion.Stability
import MathResearch.Packing

/-!
# The adjacent-pair example on pp. 42–43 of Arredondo's thesis
-/

namespace MathResearch.Nesting.Word

open Finset
variable {n k : ℕ}

def pairs (n : ℕ) : Word n where
  l i := 2 * i.val
  r i := 2 * i.val + 1
  ordered := by intro i; omega
  bounded := by intro i; omega
  left_unique := by intro i j he; omega
  right_unique := by intro i j he; omega
  separate := by intro i j; omega

@[simp] theorem pairs_no_arrow (i j : Fin n) : ¬(pairs n).Hits i j := by
  simp only [Hits,pairs]
  omega

theorem pairs_index (hn : 0 < n) : (pairs n).HasIndex 1 := by
  have h : (pairs n).Timing univ 1 (fun _ => 0) := by
    refine ⟨by simp,by simp,?_⟩
    intro x hx y hy z hz ne xy
    exact False.elim (pairs_no_arrow _ _ xy)
  obtain ⟨i,hi⟩ := (pairs n).has_index
  have hu := hi.lower h
  simp only [card_univ, Fintype.card_fin] at hu
  have hl := hi.positive hn
  have e : i = 1 := by omega
  exact e ▸ hi

def breakPairs (hn : 2 ≤ n) : Gaps n := ⟨1,3,by decide,by omega⟩

theorem pairs_uncovered (hn : 2 ≤ n) : ¬(pairs n).Covered 1 (breakPairs hn) := by
  rintro ⟨X,b,t,⟨ht,he⟩,c,hc⟩
  have le : X.card ≤ n := by simpa using card_le_univ X
  have hc' := hc.bound
  have full : X = univ := eq_univ_of_card X (by rw [Fintype.card_fin]; omega)
  subst X
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ti := ht.bound i (mem_univ _)
  have tj := ht.bound j (mem_univ _)
  have bad := hc.center i (mem_univ _) j (mem_univ _) (by simp [i,j])
    (by simp [fromNew, pairs, breakPairs, i]) (by simp [fromNew, pairs, breakPairs, j])
    (by omega) (by omega)
  simp [Allowed] at bad

/-- On every word 1122...nn with n ≥ 2, putting one new endpoint
    halfway through each of the first two pairs raises the index to two. -/
theorem pairs_counterexample (hn : 2 ≤ n) :
    (pairs n).HasIndex 1 ∧ ((pairs n).augment (breakPairs hn)).HasIndex 2 ∧
      ¬(pairs n).Stable 1 := by
  have hw := pairs_index (n := n) (by omega)
  obtain ⟨i,hi⟩ := ((pairs n).augment (breakPairs hn)).has_index
  have eq := (uncovered_iff hw hi).mp (pairs_uncovered hn)
  subst i
  exact ⟨hw,hi,fun h => pairs_uncovered hn ((question_one hw).mp h _)⟩

theorem one_stable : (pairs 1).Stable 1 := by
  intro g i hi
  have := hi.capacity.at_least_two (by decide)
  omega

end MathResearch.Nesting.Word
