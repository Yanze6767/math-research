import MathResearch.Chord.SmallCheck

/-!
# Completeness at the exceptional orders

Apply the finite checks to the positions in an arbitrary input diagram.
Each match of pairs gives an actual bijection of the labels.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n : ℕ} {w : Diagram n} {x y z : Fin n}

theorem two_list (w : Diagram 2) : ∃ b, w.Equivalent (exampleTwo b) := by
  let a : Fin 4 := ⟨w.l 0, w.lBound 0⟩
  let b : Fin 4 := ⟨w.r 0, w.bounded 0⟩
  let c : Fin 4 := ⟨w.l 1, w.lBound 1⟩
  let d : Fin 4 := ⟨w.r 1, w.bounded 1⟩
  have ne : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨s,j,all⟩ := check_two a b c d (w.ordered 0) (w.ordered 1)
    (fun e => ne (w.left_unique _ _ (congrArg Fin.val e)))
    (fun e => ne (w.right_unique _ _ (congrArg Fin.val e)))
    (fun e => w.separate 0 1 (congrArg Fin.val e))
    (fun e => w.separate 1 0 (congrArg Fin.val e))
  refine ⟨j, equivalent_of_pairs s.isLt ?_⟩
  intro i
  rcases all i with h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

private theorem Triangle.turn (h : w.Triangle x y z) : w.Triangle y z x :=
  ⟨h.2.2, cross_rev h.1, cross_rev h.2.1⟩

private theorem Triangle.flip (h : w.Triangle x y z) : w.Triangle y x z :=
  ⟨cross_rev h.1, h.2.2, h.2.1⟩

private theorem Triangle.sorted (t : w.Triangle x y z) :
    ∃ i j k, w.Triangle i j k ∧ w.l i < w.l j ∧ w.l j < w.l k := by
  have a := mt (w.left_unique x y) (crossed_ne t.1)
  have b := mt (w.left_unique x z) (crossed_ne t.2.1)
  have c := mt (w.left_unique y z) (crossed_ne t.2.2)
  rcases lt_or_gt_of_ne a with xy | yx
  · rcases lt_or_gt_of_ne c with yz | zy
    · exact ⟨x,y,z,t,xy,yz⟩
    · rcases lt_or_gt_of_ne b with xz | zx
      · exact ⟨x,z,y,t.flip.turn,xz,zy⟩
      · exact ⟨z,x,y,t.turn.turn,zx,xy⟩
  · rcases lt_or_gt_of_ne b with xz | zx
    · exact ⟨y,x,z,t.flip,yx,xz⟩
    · rcases lt_or_gt_of_ne c with yz | zy
      · exact ⟨y,z,x,t.turn,yz,zx⟩
      · exact ⟨z,y,x,t.turn.flip,zy,yx⟩

private theorem fresh_foot {p : ℕ} {u : Fin n} (h : w.Foot u p)
    (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z) :
    Fresh p (w.l x) (w.l y) (w.l z) (w.r x) (w.r y) (w.r z) :=
  ⟨fun e => ux (h.unique (Or.inl e)), fun e => uy (h.unique (Or.inl e)),
   fun e => uz (h.unique (Or.inl e)), fun e => ux (h.unique (Or.inr e)),
   fun e => uy (h.unique (Or.inr e)), fun e => uz (h.unique (Or.inr e))⟩

theorem four_list (w : Diagram 4) (range : w.Two 1 2) : ∃ j, w.Equivalent (exampleFour j) := by
  obtain ⟨i,j,k,t⟩ := (four_iff w).mp range
  obtain ⟨x,y,z,tri,ab,bc⟩ := t.sorted
  have xy := cross_order tri.1
  have xz := cross_order tri.2.1
  have yz := cross_order tri.2.2
  have cd : w.l z < w.r x := by omega
  have de : w.r x < w.r y := by omega
  have ef : w.r y < w.r z := by omega
  obtain ⟨u,hu⟩ := unused ({x,y,z} : Finset (Fin 4)) (lt_of_le_of_lt card_le_three (by decide))
  simp only [mem_insert, mem_singleton, not_or] at hu
  obtain ⟨ux,uy,uz⟩ := hu
  let L (i : Fin 4) : Fin 8 := ⟨w.l i,w.lBound i⟩
  let R (i : Fin 4) : Fin 8 := ⟨w.r i,w.bounded i⟩
  have fp := fresh_foot (show w.Foot u (w.l u) from Or.inl rfl) ux uy uz
  have fq := fresh_foot (show w.Foot u (w.r u) from Or.inr rfl) ux uy uz
  obtain ⟨s,r,all⟩ := check_four (L x) (L y) ab (L z) bc (R x) cd (R y) de (R z) ef
    (L u) fp (R u) (w.ordered u) fq
  refine ⟨r, equivalent_of_pairs s.isLt ?_⟩
  intro a
  rcases all a with h | h | h | h
  · exact ⟨x,h⟩
  · exact ⟨y,h⟩
  · exact ⟨z,h⟩
  · exact ⟨u,h⟩

/-- The two representatives at order two, including existence,
completeness and inequivalence even under reflection. -/
theorem exceptional_two :
    (∀ w : Diagram 2, w.Two 0 1 ∧ ∃ b, w.Equivalent (exampleTwo b)) ∧
    (∀ a b, a ≠ b → ¬(exampleTwo a).Dihedral (exampleTwo b)) :=
  ⟨fun w => ⟨every_two w, two_list w⟩, two_distinct⟩

/-- The four representatives at order four, for the range {1,2}. -/
theorem exceptional_four :
    (∀ j, (exampleFour j).Two 1 2) ∧
    (∀ w : Diagram 4, w.Two 1 2 → ∃ j, w.Equivalent (exampleFour j)) ∧
    (∀ j k, j ≠ k → ¬(exampleFour j).Dihedral (exampleFour k)) :=
  ⟨four_range, four_list, four_distinct⟩

end MathResearch.Chord.Diagram
