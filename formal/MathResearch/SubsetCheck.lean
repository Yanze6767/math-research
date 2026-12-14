import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# A finite subset check with pruning

Search both branches for every letter unless a predicate rejects a partial
choice. Correctness requires only that no sublist of the target set can be
rejected. The order of the list, or even the absence of duplicates, is
irrelevant to the upper bound.
-/

namespace MathResearch.SubsetCheck

open Finset

variable {α : Type}

/-- The second list is the current selection, newest letter first. -/
def covers (reject : List α → Bool) (cap : ℕ) : List α → List α → Bool
  | [], chosen => decide (chosen.length ≤ cap)
  | x :: xs, chosen =>
    covers reject cap xs chosen &&
      (reject (x :: chosen) ||
        (decide (chosen.length < cap) && covers reject cap xs (x :: chosen)))

theorem sound [DecidableEq α] {reject : List α → Bool} {cap : ℕ} (X : Finset α)
    (safe : ∀ L, (∀ x ∈ L, x ∈ X) → reject L = false)
    {xs chosen : List α} (test : covers reject cap xs chosen = true)
    (hsub : X ⊆ xs.toFinset ∪ chosen.toFinset)
    (hmem : ∀ x ∈ chosen, x ∈ X) : X.card ≤ cap := by
  induction xs generalizing chosen with
  | nil =>
    have h : X ⊆ chosen.toFinset := by simpa using hsub
    exact (card_le_card h).trans (chosen.toFinset_card_le.trans (of_decide_eq_true test))
  | cons x xs ih =>
    rw [covers, Bool.and_eq_true] at test
    by_cases hx : x ∈ X
    · have m : ∀ y ∈ x :: chosen, y ∈ X := by
        simpa using And.intro hx hmem
      rw [safe _ m, Bool.false_or, Bool.and_eq_true] at test
      apply ih test.2.2 _ m
      intro y hy
      specialize hsub hy
      simp only [List.toFinset_cons, mem_union, mem_insert] at hsub ⊢
      tauto
    · apply ih test.1 _ hmem
      intro y hy
      have hn : y ≠ x := by rintro rfl; exact hx hy
      simpa [hn] using hsub hy

theorem bound [DecidableEq α] {reject : List α → Bool} {cap : ℕ} (X : Finset α)
    (safe : ∀ L, (∀ x ∈ L, x ∈ X) → reject L = false)
    {xs : List α} (all : ∀ x, x ∈ xs)
    (test : covers reject cap xs [] = true) : X.card ≤ cap := by
  refine sound X safe test ?_ (by simp)
  exact fun x _ => mem_union.mpr (Or.inl (List.mem_toFinset.mpr (all x)))

/-- Test only triples which use the newest letter. Both orders of the
other two letters are visited by the two loops. -/
def triple (bad : α → α → α → Bool) : List α → Bool
  | [] => false
  | x :: xs => xs.any fun y => xs.any fun z => bad x y z || bad y x z

theorem triple_safe {X : Finset α} {bad : α → α → α → Bool}
    (ok : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, bad x y z = false)
    (L : List α) (inside : ∀ x ∈ L, x ∈ X) : triple bad L = false := by
  cases L with
  | nil => rfl
  | cons x xs =>
    by_contra not_false
    have result : triple bad (x :: xs) = true := Bool.eq_true_of_not_eq_false not_false
    simp only [triple, List.any_eq_true, Bool.or_eq_true] at result
    obtain ⟨y, hy, z, hz, h⟩ := result
    have mx := inside x (List.mem_cons_self ..)
    have my := inside y (List.mem_cons_of_mem _ hy)
    have mz := inside z (List.mem_cons_of_mem _ hz)
    simp [ok x mx y my z mz, ok y my x mx z mz] at h

end MathResearch.SubsetCheck
