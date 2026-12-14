import MathResearch.Chord.Separated

/-!
# Conjecture 3.2 of Burns, Jonoska and Saito

Every chord diagram whose orientable genus range has two values has
range {0,1} or {1,2}. The proof quantifies over every number of chords
and all four choices of attachment per chord. It uses no size cutoff.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n p q : ℕ} {w : Diagram n}

theorem Two.witnesses (h : w.Two p q) : w.Attains p ∧ w.Attains q :=
  ⟨(h.2 p).mpr (Or.inl rfl), (h.2 q).mpr (Or.inr rfl)⟩

theorem Two.nonempty (h : w.Two p q) : 0 < n := by
  by_contra empty
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h.witnesses
  have e : s = t := by
    funext i
    have := i.isLt
    omega
  subst t
  exact h.1.ne (hs.symm.trans ht)

theorem Two.no_separation (h : w.Two p q) : ¬w.Separated := by
  intro sep
  obtain ⟨g, a, b, c⟩ := three_of_separated sep
  have u := (h.2 _).mp a
  have v := (h.2 _).mp b
  have r := (h.2 _).mp c
  omega

/-- The two-value case of the interval property in Proposition 4.1.
Change the bands one at a time from the first choice to the second. -/
theorem Two.consecutive (h : w.Two p q) : q = p + 1 := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h.witnesses
  have lt := h.1
  by_contra gap
  let change (S : Finset (Fin n)) : Choice n := fun i => if i ∈ S then t i else s i
  have stay (S : Finset (Fin n)) : w.genus (change S) = p := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : change ∅ = s := by funext i; simp [change]
      exact (congrArg w.genus eq).trans hs
    | @insert x S _ ih =>
      have diff : ∀ i, i ≠ x → change S i = change (insert x S) i := by
        intro i ne
        simp [change, ne]
      have le := w.step diff
      have ran := (h.2 _).mp (show w.Attains (w.genus (change (insert x S))) from ⟨_,rfl⟩)
      omega
  have eq : change univ = t := by funext i; simp [change]
  have final := stay univ
  rw [eq, ht] at final
  omega

/-- Every such diagram has an explicit mixed attachment of genus one. -/
theorem Two.mixed (h : w.Two p q) : w.genus w.mixed = 1 :=
  w.mixed_genus h.nonempty h.no_separation

/-- Burns, Jonoska and Saito, *Genus Ranges of Chord Diagrams*,
arXiv:1410.6148v1, p. 5, Conjecture 3.2. -/
theorem conjecture_3_2 (w : Diagram n) (p q : ℕ) (h : w.Two p q) :
    (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by
  have one := (h.2 1).mp ⟨w.mixed, h.mixed⟩
  have next := h.consecutive
  omega

end MathResearch.Chord.Diagram
