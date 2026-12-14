import MathResearch.Packing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Intervals meeting a common cut

This is the increasing/decreasing subsequence argument of Erdős and
Szekeres in interval form. Give each interval the maximum length of a
chain strictly inside it. At a cut, equal ranks imply crossing.
See Erdős and Szekeres (1935), pp. 467–468, and Seidenberg (1959), p. 352.
Full references are in SOURCES.md and the nesting-index manuscript.
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n d : ℕ} {w : Word n} {x y z : Fin n} {A : Finset (Fin n)}

def Chain (w : Word n) (U : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → w.Contains x y ∨ w.Contains y x

def Interior (w : Word n) (x : Fin n) (U : Finset (Fin n)) : Prop :=
  w.Chain U ∧ ∀ y ∈ U, w.Contains x y

theorem Contains.trans (h : w.Contains x y) (k : w.Contains y z) : w.Contains x z :=
  ⟨lt_trans h.1 k.1, lt_trans k.2 h.2⟩

theorem Interior.extend (h : w.Interior x A) :
    w.Chain (insert x A) ∧ (insert x A).card = A.card + 1 := by
  constructor
  · intro y hy z hz ne
    rcases mem_insert.mp hy with e | hy <;> rcases mem_insert.mp hz with f | hz
    · exact False.elim (ne (e.trans f.symm))
    · exact Or.inl (e.symm ▸ h.2 z hz)
    · exact Or.inr (f.symm ▸ h.2 y hy)
    · exact h.1 y hy z hz ne
  · apply card_insert_of_notMem
    exact fun hx => (lt_irrefl _ (h.2 x hx).1)

theorem best_chain (w : Word n) (x : Fin n) :
    ∃ U, w.Interior x U ∧ ∀ V, w.Interior x V → V.card ≤ U.card := by
  classical
  let family := (univ : Finset (Fin n)).powerset.filter (w.Interior x)
  have ne : ∅ ∈ family := by simp [family, Interior, Chain]
  obtain ⟨U, h, best⟩ := exists_max_image family Finset.card ⟨∅, ne⟩
  exact ⟨U, (mem_filter.mp h).2,
    fun V hv => best V (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ V), hv⟩)⟩

theorem Capacity.ranks (h : w.Capacity d) :
    ∃ f : Fin n → ℕ, (∀ x, f x < d) ∧ ∀ x y, w.Contains x y → f y < f x := by
  obtain ⟨U, best⟩ := Classical.axiomOfChoice w.best_chain
  refine ⟨fun i => (U i).card, ?_, ?_⟩
  · intro x
    obtain ⟨chain, size⟩ := (best x).1.extend
    have uni : w.Uniform (insert x (U x)) := Or.inr chain
    have bound := h _ uni.round_self
    rw [size] at bound
    exact bound
  · intro x y xy
    obtain ⟨chain, size⟩ := (best y).1.extend
    have inner : w.Interior x (insert y (U y)) := by
      refine ⟨chain, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hmem
      · exact xy
      · exact xy.trans ((best y).1.2 z hmem)
    have le := (best x).2 _ inner
    rw [size] at le
    exact le

/-- Among intervals meeting a common point, at most `d` can occur at
each of at most `d` different ranks. -/
theorem Capacity.at_cut (h : w.Capacity d) {p : ℕ}
    (cut : ∀ x ∈ A, w.l x ≤ p ∧ p < w.r x) : A.card ≤ d * d := by
  obtain ⟨f, ranks, strict⟩ := h.ranks
  have layer (i : ℕ) : (A.filter (fun x => f x = i)).card ≤ d := by
    apply h
    apply Uniform.round_self
    left
    intro x hx y hy e
    obtain ⟨xA, xi⟩ := mem_filter.mp hx
    obtain ⟨yA, yi⟩ := mem_filter.mp hy
    have l := mt (w.left_unique x y) e
    have r := mt (w.right_unique x y) e
    have cx := cut x xA
    have cy := cut y yA
    have a : ¬w.Contains x y := fun c => by have := strict x y c; omega
    have b : ¬w.Contains y x := fun c => by have := strict y x c; omega
    unfold Contains at a b
    unfold Cross Hits
    omega
  calc
    A.card = ∑ i ∈ range d, (A.filter (fun x => f x = i)).card :=
      card_eq_sum_card_fiberwise (f := f) fun x _ => mem_range.mpr (ranks x)
    _ ≤ ∑ _i ∈ range d, d := sum_le_sum fun i _ => layer i
    _ = d * d := by simp

end MathResearch.Nesting.Word
