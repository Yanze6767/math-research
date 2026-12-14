import MathResearch.Chord.Matching
import Mathlib.Order.Interval.Finset.Nat

/-!
# Positions and short arcs

If no complete chord lies on one side of a chord, each position
on that side belongs to a different crossing neighbor. In particular
an isolated chord has adjacent feet, and a triangle chord with no
other neighbors has one arc with just two interior positions.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n : ℕ} {w : Diagram n} {x y : Fin n} {p q : ℕ}

def Foot (w : Diagram n) (x : Fin n) (p : ℕ) : Prop := p = w.l x ∨ p = w.r x

def Pair (w : Diagram n) (x : Fin n) (p q : ℕ) : Prop :=
  (p = w.l x ∧ q = w.r x) ∨ (p = w.r x ∧ q = w.l x)

theorem Foot.unique (h : w.Foot x p) (k : w.Foot y p) : x = y := by
  rcases h with rfl | rfl <;> rcases k with e | e
  · exact w.left_unique _ _ e
  · exact False.elim (w.separate _ _ e)
  · exact False.elim (w.separate _ _ e.symm)
  · exact w.right_unique _ _ e

theorem Pair.left (h : w.Pair x p q) : w.Foot x p :=
  h.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)

theorem Pair.right (h : w.Pair x p q) : w.Foot x q :=
  h.elim (fun a => Or.inr a.2) (fun a => Or.inl a.2)

theorem Pair.other (h : w.Pair x p q) {r : ℕ} (k : w.Foot x r) : r = p ∨ r = q := by
  unfold Pair at h
  unfold Foot at k
  omega

theorem occupied (w : Diagram n) (p : ℕ) (hp : p < 2*n) : ∃ x, w.Foot x p := by
  let f := fun u : Fin n × Bool => w.pos u.1 u.2
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    obtain ⟨rfl, rfl⟩ := w.pos_unique i j a b eq
    rfl
  have sub : univ.image f ⊆ range (2*n) := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (w.pos_lt _ _)
  have eq : univ.image f = range (2*n) := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj]
    simp [Fintype.card_prod, mul_comm])
  obtain ⟨⟨i,a⟩, _, e⟩ := mem_image.mp (show p ∈ univ.image f by rw [eq]; exact mem_range.mpr hp)
  exact ⟨i, by cases a; exact Or.inl e.symm; exact Or.inr e.symm⟩

def arc (w : Diagram n) (x : Fin n) (out : Bool) : Finset ℕ :=
  if out then range (w.l x) ∪ Ico (w.r x + 1) (2*n) else Ioo (w.l x) (w.r x)

theorem arc_size (w : Diagram n) (x : Fin n) (out : Bool) :
    (w.arc x out).card =
    if out then 2*n - (w.r x - w.l x) - 1 else w.r x - w.l x - 1 := by
  cases out
  · simp [arc]
  · have sep : Disjoint (range (w.l x)) (Ico (w.r x + 1) (2*n)) := by
      apply disjoint_left.mpr
      intro p l r
      rw [mem_range] at l
      rw [mem_Ico] at r
      have := w.ordered x
      omega
    simp [arc, card_union_of_disjoint sep]
    have := w.ordered x
    have := w.bounded x
    omega

theorem arc_bound (w : Diagram n) {out : Bool} (h : p ∈ w.arc x out) : p < 2*n := by
  have := w.bounded x
  have := w.ordered x
  cases out <;> simp [arc] at h <;> omega

theorem one_side (no : ¬w.Separated) (x : Fin n) :
    ∃ out, ∀ j, (w.l j ∈ w.arc x out ∨ w.r j ∈ w.arc x out) → w.Cross x j := by
  by_cases h : w.Wrap x
  · refine ⟨true, ?_⟩
    intro j e
    have miss : ¬w.Outside x j := fun c => away_wrap no c h
    have a := w.separate x j
    have b := w.separate j x
    have lx := w.ordered x
    have lj := w.ordered j
    simp [arc] at e
    have neq : x ≠ j := by rintro rfl; omega
    have := mt (w.left_unique x j) neq
    have := mt (w.right_unique x j) neq
    unfold Outside Nesting.Word.Contains at miss
    unfold Nesting.Word.Cross Nesting.Word.Hits
    omega
  · refine ⟨false, ?_⟩
    intro j e
    have miss : ¬w.Contains x j := fun c => h ⟨j,c⟩
    have ll := w.left_unique x j
    have rr := w.right_unique x j
    have a := w.separate x j
    have b := w.separate j x
    have lx := w.ordered x
    have lj := w.ordered j
    simp [arc] at e
    have neq : x ≠ j := by rintro rfl; omega
    have := mt ll neq
    have := mt rr neq
    unfold Nesting.Word.Contains at miss
    unfold Nesting.Word.Cross Nesting.Word.Hits
    omega

theorem short_arc (no : ¬w.Separated) (x : Fin n) (S : Finset (Fin n))
    (neighbors : ∀ j, w.Cross x j → j ∈ S) :
    w.r x ≤ w.l x + S.card + 1 ∨ 2*n + w.l x ≤ w.r x + S.card + 1 := by
  obtain ⟨out, h⟩ := one_side no x
  let f (j : Fin n) := if w.l j ∈ w.arc x out then w.l j else w.r j
  have incl : w.arc x out ⊆ S.image f := by
    intro p hp
    obtain ⟨j, jh⟩ := w.occupied p (w.arc_bound hp)
    have either : w.l j ∈ w.arc x out ∨ w.r j ∈ w.arc x out := by
      rcases jh with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    have c := h j either
    refine mem_image.mpr ⟨j, neighbors j c, ?_⟩
    rcases jh with rfl | rfl
    · exact if_pos hp
    · apply if_neg
      intro hl
      have ord := cross_order c
      cases out <;> simp [arc] at hl hp <;> omega
  have bound := (card_le_card incl).trans card_image_le
  rw [arc_size] at bound
  cases out <;> simp only [Bool.false_eq_true, ↓reduceIte] at bound <;> omega

theorem Adjacent.distance (h : w.Adjacent x) (no : ¬w.Separated) :
    w.r x = w.l x + 1 ∨ (w.l x = 0 ∧ w.r x + 1 = 2*n) := by
  have small := short_arc no x ∅ fun j c => False.elim (h.isolated j c)
  rw [card_empty] at small
  have := w.bounded x
  have := w.ordered x
  omega

end MathResearch.Chord.Diagram
