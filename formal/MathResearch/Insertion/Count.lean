import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import MathResearch.Insertion.Unit

/-!
# Exact number of preserving gap pairs in the adjacent-pair family
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n : ℕ}

open scoped Classical in
/-- For each second gap q, the possible first gaps preserving index k. -/
noncomputable def preserving (w : Word n) (k q : ℕ) : Finset ℕ :=
  (range (q+1)).filter fun p =>
    ∃ g : Gaps n, g.p = p ∧ g.q = q ∧ (w.augment g).HasIndex k

theorem pairs_end_iff (g : Gaps n) :
    (pairs n).Covered 1 g ↔ 2*((g.q-1)/2) ≤ g.p := by
  rw [pairs_covered_iff]
  refine ⟨fun h => ?_,fun bound i j hi hj => ?_⟩
  · by_contra hn
    have := g.bound
    let i : Fin n := ⟨g.p/2, by omega⟩
    let j : Fin n := ⟨(g.q-1)/2, by omega⟩
    have hi : (pairs n).fromNew g i := by simp only [fromNew,pairs,i]; omega
    have hj : (pairs n).fromNew g j := by simp only [fromNew,pairs,j]; omega
    have he := congrArg Fin.val (h i j hi hj)
    simp only [i,j] at he
    omega
  · simp only [fromNew,pairs] at hi hj
    omega

theorem pairs_row (hn : 0 < n) {q : ℕ} (hq : q ≤ 2*n) :
    (pairs n).preserving 1 q = Icc (2*((q-1)/2)) q := by
  ext p
  simp only [preserving,mem_filter,mem_range,mem_Icc]
  constructor
  · rintro ⟨_,g,rfl,rfl,h⟩
    exact ⟨(pairs_end_iff g).mp ((covered_iff (pairs_index hn) h).mpr rfl),g.order⟩
  · rintro ⟨le,ord⟩
    let g : Gaps n := ⟨p,q,ord,hq⟩
    obtain ⟨k,hk⟩ := ((pairs n).augment g).has_index
    have he := (covered_iff (pairs_index hn) hk).mp ((pairs_end_iff g).mpr le)
    exact ⟨by omega,g,rfl,rfl,he ▸ hk⟩

theorem pairs_count (hn : 0 < n) :
    ∑ q ∈ range (2*n+1), ((pairs n).preserving 1 q).card = 5*n+1 := by
  have step (m : ℕ) (hm : m ≤ n) :
      ∑ q ∈ range (2*m+1), ((pairs n).preserving 1 q).card = 5*m+1 := by
    induction m with
    | zero => simp [pairs_row hn (Nat.zero_le (2*n))]
    | succ m ih =>
      rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, sum_range_succ, sum_range_succ,
        ih (by omega),pairs_row hn (show 2*m+1 ≤ 2*n by omega),
        pairs_row hn (show 2*m+1+1 ≤ 2*n by omega),Nat.card_Icc,Nat.card_Icc]
      omega
  exact step n le_rfl

end MathResearch.Nesting.Word
