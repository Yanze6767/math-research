import MathResearch.Witness

/-!
# A five-letter obstruction to finishing in two rounds

Every surviving six-letter set contains a choice of C or D, a choice
of M or N, and all of R, S and T. The two crossings force equal times,
and the nested intervals between them force two strict inequalities.
-/

namespace MathResearch.Nesting

open Finset

def layered (L : List (Fin 20)) : Bool :=
  decide (17 ∈ L ∧ 18 ∈ L ∧ 19 ∈ L ∧ (2 ∈ L ∨ 3 ∈ L) ∧ (12 ∈ L ∨ 13 ∈ L))

theorem needs_three {X : Finset (Fin 20)} {b : ℕ} {t : Fin 20 → ℕ}
    (h : witness.Schedule X b t) (hr : 17 ∈ X) (hs : 18 ∈ X) (ht : 19 ∈ X)
    (hc : 2 ∈ X ∨ 3 ∈ X) (hm : 12 ∈ X ∨ 13 ∈ X) : 3 ≤ b := by
  obtain ⟨c, cX, ci⟩ : ∃ c ∈ X, c = 2 ∨ c = 3 := by
    rcases hc with e | e
    · exact ⟨2, e, Or.inl rfl⟩
    · exact ⟨3, e, Or.inr rfl⟩
  obtain ⟨m, mX, mi⟩ : ∃ m ∈ X, m = 12 ∨ m = 13 := by
    rcases hm with e | e
    · exact ⟨12, e, Or.inl rfl⟩
    · exact ⟨13, e, Or.inr rfl⟩
  have casesMC : ∀ i j, (i = 12 ∨ i = 13) → (j = 2 ∨ j = 3) →
      witness.Cross i j ∧ witness.Conflict i j 17 := by decide +kernel
  obtain ⟨mc, mcr⟩ := casesMC m c mi ci
  have st : witness.Cross 18 19 := by decide +kernel
  have rst : witness.Conflict 17 18 19 := by decide +kernel
  have lt₁ : t m < t 17 := by
    refine lt_of_le_of_ne (h.order m mX 17 hr mcr.2.1) ?_
    intro eq
    exact h.conflict mX cX hr (h.cross_time mX cX mc) eq mcr
  have lt₂ : t 17 < t 18 := by
    refine lt_of_le_of_ne (h.order 17 hr 18 hs rst.1) ?_
    intro eq
    exact h.conflict hr hs ht eq (eq.trans (h.cross_time hs ht st)) rst
  have := h.bound 18 hs
  omega

def twoRounds (L : List (Fin 20)) : Bool := inducedPath L || layered L

theorem two_safe {X : Finset (Fin 20)} {b : ℕ} {t : Fin 20 → ℕ}
    (h : witness.Schedule X b t) (hb : b ≤ 2) (L : List (Fin 20))
    (hm : ∀ x ∈ L, x ∈ X) : twoRounds L = false := by
  rw [twoRounds, path_safe h L hm, Bool.false_or, layered, decide_eq_false_iff_not]
  rintro ⟨r, s, u, c, m⟩
  have := needs_three h (hm _ r) (hm _ s) (hm _ u)
    (c.imp (hm _) (hm _)) (m.imp (hm _) (hm _))
  omega

end MathResearch.Nesting
