import MathResearch.Chord.Small

/-!
# The six exceptional representatives

The four words with a triangle are obtained by putting one end of
a fourth chord before 123123 and the other end after j = 0, 1, 2 or 3
of its letters. The resulting words are 44123123, 41423123, 41243123,
41234123. The two smaller representatives are 1122 and 1212.
-/

namespace MathResearch.Chord.Diagram

variable {n : ℕ}

def exampleFour (j : Fin 4) : Diagram 4 where
  l := fun i => if i.val = 3 then 0 else if i.val < j.val then i.val + 1 else i.val + 2
  r := fun i => if i.val = 3 then j.val + 1 else i.val + 5
  ordered := by intro i; split_ifs <;> omega
  bounded := by intro i; split_ifs <;> omega
  left_unique := by intro i k h; apply Fin.ext; split_ifs at h <;> omega
  right_unique := by intro i k h; apply Fin.ext; split_ifs at h <;> omega
  separate := by intro i k; split_ifs <;> omega

def exampleTwo (b : Bool) : Diagram 2 :=
  if b then standard (show 2 ≤ 2 by decide) else standard (show 1 ≤ 2 by decide)

instance (w : Diagram n) (i : Fin n) (p q : ℕ) : Decidable (w.Pair i p q) := by
  unfold Pair
  infer_instance

instance (w : Diagram n) (i j k : Fin n) : Decidable (w.Triangle i j k) := by
  unfold Triangle
  infer_instance

theorem four_range (j : Fin 4) : (exampleFour j).Two 1 2 := by
  have all : ∀ k, (exampleFour k).Triangle 0 1 2 := by decide +kernel
  exact (four_iff _).mpr ⟨0,1,2,all j⟩

/-- Test whether a given rotation, with optional reflection, sends
every pair of v to a pair of w. No relabeling is fixed in advance. -/
def transform (n s : ℕ) (flip : Bool) (p : ℕ) :=
  rot n s (if flip then 2*n-1-p else p)

def Aligned (w v : Diagram n) (s : Fin (2*n)) (flip : Bool) : Prop :=
  ∀ i, ∃ j, w.Pair j (transform n s flip (v.l i)) (transform n s flip (v.r i))

instance (w v : Diagram n) (s : Fin (2*n)) (b : Bool) : Decidable (w.Aligned v s b) := by
  unfold Aligned
  infer_instance

def Dihedral (w v : Diagram n) : Prop := ∃ s b, w.Aligned v s b

instance (w v : Diagram n) : Decidable (w.Dihedral v) := by
  unfold Dihedral
  infer_instance

theorem Equivalent.dihedral {w v : Diagram n} (e : w.Equivalent v) : w.Dihedral v := by
  obtain ⟨s,hs,σ,h⟩ := e
  exact ⟨⟨s,hs⟩,false,fun i => ⟨σ i,h i⟩⟩

theorem four_distinct : ∀ j k, j ≠ k → ¬(exampleFour j).Dihedral (exampleFour k) := by
  decide +kernel

theorem two_distinct : ∀ a b, a ≠ b → ¬(exampleTwo a).Dihedral (exampleTwo b) := by
  decide +kernel

def SamePair (p q a b : ℕ) : Prop := (p = a ∧ q = b) ∨ (p = b ∧ q = a)

instance (p q a b : ℕ) : Decidable (SamePair p q a b) := by unfold SamePair; infer_instance

theorem SamePair.pair {w : Diagram n} {p q : ℕ} {i : Fin n}
    (h : SamePair p q (w.l i) (w.r i)) : w.Pair i p q := h

end MathResearch.Chord.Diagram
