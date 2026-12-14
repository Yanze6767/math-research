import MathResearch.Edge.Tally

/-!
# Exact generalized genus frequencies at an arbitrary edge
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

/- Arredondo, 2014 thesis, Definition 4.9, p. 32. -/
open Form
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [DecidableEq V]
variable {D : Disk ι} (B : Model D V) (k g d : ℕ)

def Cell (D : Disk ι) (k g d : ℕ) (s : Mask ι) :=
  Gives D s g ∧ ((Unifacial D s k ∧ g = d+1) ∨ (¬Unifacial D s k ∧ g = d))

theorem gives_eq (s : Mask ι) : Gives D s g ↔ handles (matrix D s) = g := by
  have h := euler D s
  unfold Gives
  omega

theorem cell_iff (s : Mask ι) :
    Cell D k g d s ↔ (handles (matrix D s), handles (cut D s k)) = (g,d) := by
  obtain ⟨ho,ht⟩ := cut_handles D s k (euler D s)
  rw [Cell,gives_eq,Prod.mk.injEq]
  by_cases h : Unifacial D s k
  · have := ho.mp h
    simp only [h,true_and,not_true_eq_false,false_and,or_false]
    omega
  · have := ht.mp h
    simp only [h,false_and,not_false_eq_true,true_and,false_or]
    omega

noncomputable def count (D : Disk ι) (k g : ℕ) (one : Bool) := by
  classical
  exact (univ.filter fun s : Mask ι =>
    Gives D s g ∧ (if one then Unifacial D s k else ¬ Unifacial D s k)).card

namespace Model

theorem support :
    0 < B.tally k g d ↔ ∃ s : Mask ι, Cell D k g d s := by
  simp only [tally_eq,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and,cell_iff]

theorem frequencies :
    count D k g true = (if g = 0 then 0 else B.tally k g (g-1)) ∧
    count D k g false = B.tally k g g := by
  classical
  have eq (d : ℕ) : B.tally k g d = (univ.filter (Cell D k g d)).card := by
    rw [tally_eq]
    congr 1
    ext s
    simp [cell_iff]
  constructor
  · by_cases hz : g = 0
    · rw [if_pos hz,count,card_eq_zero]
      ext s
      simp only [mem_filter,mem_univ,true_and,↓reduceIte,notMem_empty,iff_false]
      rintro ⟨h,h'⟩
      have := (cut_handles D s k h).1.mp h'
      omega
    · rw [if_neg hz,eq,count]
      congr 1
      ext s
      simp [Cell,show g-1+1 = g by omega,show g ≠ g-1 by omega]
  · rw [eq,count]
    congr 1
    ext s
    simp [Cell]

theorem gives_iff_tally :
    (∃ s : Mask ι, Gives D s g) ↔ ∃ d, 0 < B.tally k g d := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨handles (cut D s k),(B.support k g _).mpr
      ⟨s,(cell_iff k g _ s).mpr (Prod.ext ((gives_eq _ s).mp h) rfl)⟩⟩
  · rintro ⟨d,h⟩
    obtain ⟨s,hs,_⟩ := (B.support k g d).mp h
    exact ⟨s,hs⟩

theorem single_iff_tally :
    (∃ s : Mask ι, Gives D s g ∧ Unifacial D s k) ↔ ∃ d, 0 < B.tally k g d ∧ d < g := by
  constructor
  · rintro ⟨s,h,h'⟩
    have e := (cut_handles D s k h).1.mp h'
    exact ⟨_,(B.support k g _).mpr ⟨s,h,.inl ⟨h',e⟩⟩,by omega⟩
  · rintro ⟨d,h,lt⟩
    obtain ⟨s,hs,o|t⟩ := (B.support k g d).mp h
    · exact ⟨s,hs,o.1⟩
    · exact False.elim (lt.ne t.2.symm)

theorem distinct_iff_tally :
    (∃ s : Mask ι, Gives D s g ∧ ¬Unifacial D s k) ↔ 0 < B.tally k g g := by
  rw [B.support]
  simp [Cell]

end Model
end MathResearch.Rigid.Edge
