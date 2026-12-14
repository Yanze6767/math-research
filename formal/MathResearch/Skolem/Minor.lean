import MathResearch.Skolem.Odd
import MathResearch.Skolem.Two

/-!
# The two surviving terms of the odd determinant
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

def label (i : Fin n) : ℤ := i.val + 1
def alter (r s : Fin n) (x y : ℤ) : Index n :=
  fun i => if i = r then x else if i = s then y else oddList n i

@[simp] theorem alter_left (r s : Fin n) (x y : ℤ) : alter r s x y r = x := by simp [alter]
theorem alter_right {r s : Fin n} (h : r ≠ s) (x y : ℤ) : alter r s x y s = y := by
  simp [alter,h.symm]

theorem alter_other {r s i : Fin n} (hr : i ≠ r) (hs : i ≠ s) (x y : ℤ) :
    alter r s x y i = oddList n i := by simp [alter,hr,hs]

theorem slot_permutation {r s : Fin n} (σ : Equiv.Perm (Fin n))
    (fixed : ∀ i, i ≠ r → i ≠ s → σ i = i) : σ = 1 ∨ σ = Equiv.swap r s := by
  have im (i : Fin n) (h : i = r ∨ i = s) : σ i = r ∨ σ i = s := by
    by_contra! e
    have t := σ.injective (fixed _ e.1 e.2)
    exact h.elim (fun z => e.1 (t.trans z)) (fun z => e.2 (t.trans z))
  by_cases eq : r = s
  · subst s
    left
    apply Equiv.ext
    intro i
    by_cases e : i = r
    · subst i
      exact (im r (Or.inl rfl)).elim id id
    · exact fixed i e e
  rcases im r (Or.inl rfl) with u | u
  · have v : σ s = s := (im s (Or.inr rfl)).resolve_left
      (fun w => eq (σ.injective (u.trans w.symm)))
    left
    apply Equiv.ext
    intro i
    by_cases e : i = r
    · subst i; exact u
    by_cases e' : i = s
    · subst i; exact v
    exact fixed i e e'
  · have v : σ s = r := (im s (Or.inr rfl)).resolve_right
      (fun w => eq (σ.injective (u.trans w.symm)))
    right
    apply Equiv.ext
    intro i
    rw [Equiv.swap_apply_def]
    split
    · subst i; exact u
    split
    · subst i; exact v
    · exact fixed i (by assumption) (by assumption)

def weight (i : Fin n) (x : ℤ) : Wave.F := (difference (oddList n i) x : ℤ)

@[simp] theorem weight_self (i : Fin n) : weight i (oddList n i) = 1 := by
  have h : oddList n i ≠ -oddList n i := by unfold oddList; omega
  simp [weight,difference,h]

theorem weight_other {i j : Fin n} (ne : i ≠ j) : weight i (oddList n j) = 0 := by
  have h : oddList n j ≠ -oddList n i := by unfold oddList; omega
  have h' : oddList n j ≠ oddList n i := by unfold oddList; omega
  simp [weight,difference,h,h']

theorem weight_product {r s : Fin n} (h : r ≠ s) (x y : ℤ) (σ : Equiv.Perm (Fin n))
    (fixed : ∀ i, i ≠ r → i ≠ s → σ i = i) :
    ∏ i, weight (σ i) (alter r s x y i) = weight (σ r) x * weight (σ s) y := by
  rw [← prod_subset (subset_univ ({r,s} : Finset (Fin n))) ?_,prod_pair h,
    alter_left,alter_right h]
  intro i _ hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  rw [fixed i hi.1 hi.2,alter_other hi.1 hi.2,weight_self]

theorem sign_mod_two (u : ℤˣ) : ((u : ℤ) : Wave.F) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> decide +kernel

theorem minor {r s : Fin n} (h : r ≠ s) (x y : ℤ) :
    ((full n (alter r s x y) : ℤ) : Wave.F) =
      weight r x * weight s y + weight s x * weight r y := by
  rw [cf_full,Int.cast_sum]
  simp only [Int.cast_mul,sign_mod_two,one_mul,Int.cast_prod]
  change (∑ σ : Equiv.Perm (Fin n), ∏ i, weight (σ i) (alter r s x y i)) = _
  have ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap r s := by
    intro e
    exact h (show (1 : Equiv.Perm (Fin n)) r = s by rw [e,Equiv.swap_apply_left])
  rw [← sum_subset (subset_univ ({1,Equiv.swap r s} : Finset (Equiv.Perm (Fin n)))) ?_,
    sum_pair ne,weight_product h x y 1 (by simp),
    weight_product h x y (Equiv.swap r s) (fun _ a b => Equiv.swap_apply_of_ne_of_ne a b),
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  · rfl
  · intro σ _ hσ
    by_contra hz
    apply hσ
    simp only [mem_insert,mem_singleton]
    refine slot_permutation σ fun i a b => ?_
    by_contra e
    exact hz (prod_eq_zero (mem_univ i) (by
      rw [alter_other a b,weight_other e]))

end
end MathResearch.Skolem
