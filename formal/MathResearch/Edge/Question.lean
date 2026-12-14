import MathResearch.Edge.Profile
import MathResearch.Rigid.Positions

/-!
# Arredondo's two edge questions, thesis (2014), Question 2 on p. 43
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [DecidableEq V]
variable {D : Disk ι}

/-- A different rotation is allowed for each specified edge. -/
def AtMinimum (D : Disk ι) (k : ℕ) :=
  (∃ s : Mask ι, Unifacial D s k) →
  ∃ m, (∃ s : Mask ι, Gives D s m ∧ Unifacial D s k) ∧
    ∀ g, (∃ s : Mask ι, Gives D s g) → m ≤ g

def AtMaximum (D : Disk ι) (k : ℕ) :=
  ∃ m, (∃ s : Mask ι, Gives D s m ∧ ¬Unifacial D s k) ∧
    ∀ g, (∃ s : Mask ι, Gives D s g) → g ≤ m

def FirstProperty (D : Disk ι) := ∀ k < D.slots, AtMinimum D k

def SecondProperty (D : Disk ι) := ∀ k < D.slots, AtMaximum D k

namespace Model

variable (B : Model D V) (k : ℕ)

/-- If any cell below the diagonal occurs, the least first coordinate
    must also have a cell strictly below the diagonal. -/
def lowerTest :=
  (∃ g d, 0 < B.tally k g d ∧ d < g) →
  ∃ m, (∃ d, 0 < B.tally k m d ∧ d < m) ∧
    ∀ g, (∃ d, 0 < B.tally k g d) → m ≤ g

/-- The greatest first coordinate must have a diagonal cell. -/
def upperTest :=
  ∃ m, 0 < B.tally k m m ∧
    ∀ g, (∃ d, 0 < B.tally k g d) → g ≤ m

theorem somewhere :
    (∃ s : Mask ι, Unifacial D s k) ↔ ∃ g d, 0 < B.tally k g d ∧ d < g := by
  simp only [← B.single_iff_tally]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,s,euler D s,h⟩
  · rintro ⟨_,s,_,h⟩
    exact ⟨s,h⟩

theorem minimum_iff : AtMinimum D k ↔ B.lowerTest k := by
  simp only [AtMinimum,lowerTest,B.somewhere k,B.single_iff_tally k,B.gives_iff_tally k]

theorem maximum_iff : AtMaximum D k ↔ B.upperTest k := by
  simp only [AtMaximum,upperTest,B.distinct_iff_tally k,B.gives_iff_tally k]

theorem question_two :
    (FirstProperty D ↔ ∀ k < D.slots, B.lowerTest k) ∧
    (SecondProperty D ↔ ∀ k < D.slots, B.upperTest k) := by
  simp only [FirstProperty,SecondProperty,B.minimum_iff,B.maximum_iff,iff_self,and_self]

end Model

/-- The two tests use only the positions in the word. The canonical
    factorization needs no rank or nondegeneracy assumptions. -/
theorem word_criteria {n : ℕ} (w : Nesting.Word n) :
    (FirstProperty (layout w) ↔ ∀ k < 2*n, (standard (layout w)).lowerTest k) ∧
    (SecondProperty (layout w) ↔ ∀ k < 2*n, (standard (layout w)).upperTest k) :=
  (standard (layout w)).question_two

end MathResearch.Rigid.Edge
