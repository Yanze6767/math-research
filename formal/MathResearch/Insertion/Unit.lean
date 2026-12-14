import MathResearch.Insertion.Pairs

/-!
# Only the one-letter word is stable at index one
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n : ℕ} {w : Word n} {g : Gaps n}

/-- A slot at index one must include all old letters at time zero. -/
theorem covered_one_iff : w.Covered 1 g ↔
    w.Timing univ 1 (fun _ => 0) ∧ w.Slot g univ 1 (fun _ => 0) 0 := by
  constructor
  · rintro ⟨X,b,t,⟨ht,he⟩,c,hc⟩
    have le : X.card ≤ n := by simpa using card_le_univ X
    have hc' := hc.bound
    have full : X = univ := eq_univ_of_card X (by rw [Fintype.card_fin]; omega)
    have eb : b = 1 := by omega
    have ec : c = 0 := by omega
    subst X b c
    have et : t = fun _ => 0 := funext fun x => by
      have := ht.bound x (mem_univ x)
      omega
    subst t
    exact ⟨ht,hc⟩
  · rintro ⟨ht,hc⟩
    exact ⟨_,_,_,⟨ht,by simp [Nat.add_comm]⟩,_,hc⟩

private theorem fail_overlap {x y : Fin n} (xy : w.Hits x y) :
    ∃ g : Gaps n, ¬w.Covered 1 g := by
  have hx := w.ordered x
  have rx := w.bounded x
  have hxy := w.hits_ne xy
  have hl : w.l y ≠ w.l x := fun h => hxy (w.left_unique x y h.symm)
  have hr := w.separate x y
  let g : Gaps n := ⟨w.l x, w.l x+1, by omega,by omega⟩
  have one : w.toNew g x := by simp only [toNew,g]; omega
  have two : w.fromNew g x := by simp [fromNew,g]
  have three : ¬w.fromNew g y := by simp only [fromNew,g]; omega
  refine ⟨g,fun h => ?_⟩
  have bad := (covered_one_iff.mp h).2.leaf x (mem_univ x) y (mem_univ y) one xy rfl rfl
  simp [Allowed, two, three] at bad

private theorem fail_separate {x y : Fin n} (lt : w.l x < w.l y)
    (xy : ¬w.Hits x y) (yx : ¬w.Hits y x) : ∃ g : Gaps n, ¬w.Covered 1 g := by
  have hy := w.ordered y
  have ry := w.bounded y
  let g : Gaps n := ⟨w.l x,w.l y+1,by omega,by omega⟩
  have one : w.fromNew g x := by simp only [fromNew,g]; omega
  have two : w.fromNew g y := by simp only [fromNew,g]; omega
  refine ⟨g,fun h => ?_⟩
  have bad := (covered_one_iff.mp h).2.center x (mem_univ x) y (mem_univ y)
    (fun e => lt.ne (congrArg w.l e)) one two rfl rfl
  simp [Allowed, xy, yx] at bad

theorem stable_one_iff (hw : w.HasIndex 1) : w.Stable 1 ↔ n = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := hw.le_size
    by_contra hn
    let x : Fin n := ⟨0,by omega⟩
    let y : Fin n := ⟨1,by omega⟩
    have ne : w.l x ≠ w.l y := fun e =>
      (show x ≠ y from by simp [x,y]) (w.left_unique _ _ e)
    suffices ∃ g : Gaps n, ¬w.Covered 1 g by
      obtain ⟨g,hg⟩ := this
      exact hg ((question_one hw).mp h g)
    by_cases xy : w.Hits x y
    · exact fail_overlap xy
    by_cases yx : w.Hits y x
    · exact fail_overlap yx
    rcases ne.lt_or_gt with lt|lt
    · exact fail_separate lt xy yx
    · exact fail_separate lt yx xy
  · rintro rfl g i hi
    have := hi.capacity.at_least_two (by decide)
    omega

/-- At index one on adjacent pairs, the middle segment must see at most
    one old label. -/
theorem pairs_covered_iff {n : ℕ} (g : Gaps n) :
    (pairs n).Covered 1 g ↔
    ∀ i j : Fin n, (pairs n).fromNew g i → (pairs n).fromNew g j → i = j := by
  rw [covered_one_iff]
  constructor
  · rintro ⟨_,hs⟩ i j hi hj
    by_contra ne
    have bad := hs.center i (mem_univ _) j (mem_univ _) ne hi hj rfl rfl
    simp [Allowed] at bad
  · intro h
    refine ⟨⟨by simp,by simp,?_⟩, ⟨by decide,by simp,by simp,?_,?_⟩⟩
    · intro i hi j hj k hk ne ij
      exact False.elim (pairs_no_arrow _ _ ij)
    · intro i hi j hj ne ai aj
      exact False.elim (ne (h _ _ ai aj))
    · intro i hi j hj a ij
      exact False.elim (pairs_no_arrow _ _ ij)

end MathResearch.Nesting.Word
