import MathResearch.Nesting

/-!
# One-round restrictions

Every pair can be deleted in one round, as can a union of two one-round
restrictions in disjoint parts of the line. This file also relates the
largest one-round restriction to the nesting index of a word.
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n k d : ℕ} {w : Word n} {A B : Finset (Fin n)}

/-- A bound on the number of letters left for the last round. -/
def Capacity (w : Word n) (d : ℕ) : Prop :=
  ∀ U, w.Round U U → U.card ≤ d

theorem HasIndex.le_size (h : w.HasIndex k) : k ≤ n := by
  have q := h.2 _ (w.pad Reduces.empty (empty_subset univ))
  simpa using q

theorem HasIndex.capacity (h : w.HasIndex k) : w.Capacity (n + 1 - k) := by
  intro U hu
  have q := h.2 _ (w.pad hu.reduces (subset_univ U))
  have z : U.card ≤ n := by simpa using card_le_card (subset_univ U)
  simp only [card_univ, Fintype.card_fin] at q
  omega

theorem Uniform.round_self (h : w.Uniform A) : w.Round A A := by
  intro x
  constructor
  · intro hx
    exact ⟨A, ⟨⟨x, hx⟩, Subset.rfl, h, fun _ _ _ hy _ => hy⟩, hx⟩
  · rintro ⟨V, hv, hx⟩
    exact hv.2.1 hx

theorem round_singleton (w : Word n) (x : Fin n) : w.Round {x} {x} := by
  apply Uniform.round_self
  left
  simp

theorem Round.union (ha : w.Round A A) (hb : w.Round B B)
    (apart : ∀ x ∈ A, ∀ y ∈ B, w.r x < w.l y) :
    w.Round (A ∪ B) (A ∪ B) := by
  intro x
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨U, ⟨nu, sub, mono, clo⟩, xu⟩ := (ha x).mp h
      refine ⟨U, ⟨nu, sub.trans subset_union_left, mono, ?_⟩, xu⟩
      intro i hi j hj hit
      rcases mem_union.mp hj with jA | jB
      · exact clo i hi j jA hit
      · have := apart i (sub hi) j jB
        have := w.ordered j
        unfold Hits at hit
        omega
    · obtain ⟨U, ⟨nu, sub, mono, clo⟩, xu⟩ := (hb x).mp h
      refine ⟨U, ⟨nu, sub.trans subset_union_right, mono, ?_⟩, xu⟩
      intro i hi j hj hit
      rcases mem_union.mp hj with jA | jB
      · have := apart j jA i (sub hi)
        have := w.ordered j
        unfold Hits at hit
        omega
      · exact clo i hi j jB hit
  · rintro ⟨U, hU, hx⟩
    exact hU.2.1 hx

theorem round_pair (w : Word n) (x y : Fin n) : w.Round {x, y} {x, y} := by
  by_cases e : x = y
  · subst y; simpa using w.round_singleton x
  by_cases xy : w.r x < w.l y
  · simpa [Finset.pair_comm y x] using (w.round_singleton x).union (w.round_singleton y) (by simpa)
  by_cases yx : w.r y < w.l x
  · simpa [Finset.pair_comm y x] using
      (w.round_singleton y).union (w.round_singleton x) (by simpa)
  have l := mt (w.left_unique x y) e
  have r := mt (w.right_unique x y) e
  have lr := w.separate x y
  have rl := w.separate y x
  have cases : w.Cross x y ∨ w.Contains x y ∨ w.Contains y x := by
    unfold Cross Contains Hits
    omega
  apply Uniform.round_self
  rcases cases with c | t
  · left
    have rev : w.Cross y x := ⟨c.2, c.1⟩
    simp [c, rev]
  · right
    have rev := t.symm
    simp [t, rev]

/-- Two distinct letters always save a step. -/
theorem Capacity.at_least_two (hc : w.Capacity d) (hn : 2 ≤ n) : 2 ≤ d := by
  have two : 1 < (univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨x, _, y, _, ne⟩ := one_lt_card.mp two
  simpa [ne] using hc _ (w.round_pair x y)

end MathResearch.Nesting.Word
