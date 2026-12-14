import MathResearch.Layers

/-!
# A cut at the penultimate first occurrence

If the one-round capacity is at most two or three, at most zero or one
intervals, respectively, can end before that cut. Otherwise they combine
with the two last-starting intervals to contradict the capacity. Apart
from the last-starting interval, all the remaining intervals meet the cut.
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n d k : ℕ} {w : Word n} {x y : Fin n} {A : Finset (Fin n)}

theorem Capacity.early (h : w.Capacity d) (hd : d = 2 ∨ d = 3)
    (ne : x ≠ y) (ord : w.l y ≤ w.l x) (early : ∀ i ∈ A, w.r i < w.l y) :
    A.card ≤ d - 2 := by
  have small (B : Finset (Fin n)) (hb : B ⊆ A) (q : w.Round B B) : B.card + 2 ≤ d := by
    have apart : ∀ i ∈ B, ∀ j ∈ ({x, y} : Finset (Fin n)), w.r i < w.l j := by
      intro i hi j hj
      have lim := early i (hb hi)
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> omega
    have dis : Disjoint B ({x, y} : Finset (Fin n)) :=
      disjoint_left.mpr fun i hi hj => (not_lt_of_ge (w.ordered i).le) (apart i hi i hj)
    have z := h _ (q.union (w.round_pair x y) apart)
    rw [card_union_of_disjoint dis] at z
    simpa [ne] using z
  by_contra more
  rcases hd with rfl | rfl
  · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have := small {i} (singleton_subset_iff.mpr hi) (w.round_singleton i)
    simp at this
  · obtain ⟨i, hi, j, hj, nij⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have := small {i, j} (insert_subset hi (singleton_subset_iff.mpr hj)) (w.round_pair i j)
    simp [nij] at this

/-- Capacities two and three force sizes at most five and eleven. -/
theorem Capacity.size (h : w.Capacity d) (hd : d = 2 ∨ d = 3) :
    n ≤ d * d + d - 1 := by
  by_cases hn : 2 ≤ n
  · have big : 0 < (univ : Finset (Fin n)).card := by
      simp only [card_univ, Fintype.card_fin]; omega
    obtain ⟨x, hx, last⟩ := exists_max_image _ w.l (card_pos.mp big)
    let S := (univ : Finset (Fin n)).erase x
    have size : S.card = n - 1 := by simp [S]
    obtain ⟨y, hy, prev⟩ := exists_max_image S w.l (card_pos.mp (by omega))
    have ne : x ≠ y := (mem_erase.mp hy).1.symm
    let E := S.filter fun i => w.r i < w.l y
    let P := S.filter fun i => ¬ w.r i < w.l y
    have split : E.card + P.card = S.card :=
      filter_card_add_filter_neg_card_eq_card (fun i => w.r i < w.l y)
    have head : E.card ≤ d - 2 :=
      h.early hd ne (last y (mem_univ _)) fun _ iE => (mem_filter.mp iE).2
    have mid : P.card ≤ d*d := by
      apply h.at_cut (p := w.l y)
      intro i hi
      obtain ⟨iS, bound⟩ := mem_filter.mp hi
      exact ⟨prev i iS, lt_of_le_of_ne (le_of_not_gt bound) (w.separate y i)⟩
    rcases hd with rfl | rfl <;> omega
  · rcases hd with rfl | rfl <;> omega

theorem Capacity.at_least_three (hc : w.Capacity d) (hn : 6 ≤ n) : 3 ≤ d := by
  have a := hc.at_least_two (by omega)
  by_contra lt
  have e : d = 2 := by omega
  have c := hc.size (Or.inl e)
  subst d
  omega

theorem Capacity.at_least_four (hc : w.Capacity d) (hn : 12 ≤ n) : 4 ≤ d := by
  have a := hc.at_least_three (by omega)
  by_contra lt
  have e : d = 3 := by omega
  have c := hc.size (Or.inr e)
  subst d
  omega

/-- Lower bounds on the size of every word at a prescribed index. -/
theorem HasIndex.sizes (h : w.HasIndex k) :
    k ≤ n ∧ (2 ≤ k → k + 1 ≤ n) ∧ (5 ≤ k → k + 2 ≤ n) ∧ (10 ≤ k → k + 3 ≤ n) := by
  have a := h.le_size
  have b : 2 ≤ k → k + 1 ≤ n := by
    intro z
    have := h.capacity.at_least_two (by omega)
    omega
  have c : 5 ≤ k → k + 2 ≤ n := by
    intro z
    have := h.capacity.at_least_three (by omega)
    omega
  refine ⟨a, b, c, ?_⟩
  intro z
  have := h.capacity.at_least_four (by omega)
  omega

end MathResearch.Nesting.Word
