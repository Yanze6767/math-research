import MathResearch.XRay.Weights
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniqueness among doubly stochastic matrices over an ordered ring
-/

namespace MathResearch.XRay

open Finset

abbrev Grid (n : ℕ) (R : Type) := Fin n → Fin n → R
variable {n : ℕ} {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

structure Doubly (a : Grid n R) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  rows : ∀ i, ∑ j, a i j = 1
  cols : ∀ j, ∑ i, a i j = 1

def ray (a : Grid n R) (s : ℕ) : R := ∑ i, ∑ j, if i.val + j.val = s then a i j else 0
def grid (p : Perm n) : Grid n R := fun i j => if p i = j then 1 else 0

theorem doubly_grid (p : Perm n) : Doubly (grid p : Grid n R) := by
  constructor
  · intro i j
    unfold grid
    split <;> simp
  · intro i
    simp [grid]
  · intro j
    simp [grid,← Equiv.eq_symm_apply]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ray_grid (p : Perm n) (s : ℕ) : ray (grid p : Grid n R) s = ↑(xray p s) := by
  have e (i : Fin n) :
      ∑ j : Fin n, (if i.val + j.val = s then (grid p i j : R) else 0) =
      if i.val + (p i).val = s then 1 else 0 := by
    rw [sum_eq_single (p i)]
    · simp [grid]
    · intro b _ h
      simp [grid,h.symm]
    · simp
  simp only [ray,e,xray,line,card_filter,Nat.cast_sum]
  simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem fee_grid (a : Grid n R) (h : ℕ → ℤ) :
    ∑ i, ∑ j, (h (i.val + j.val) : R) * a i j =
    ∑ s ∈ range (2*n), (h s : R) * ray a s := by
  simp only [ray,mul_sum]
  rw [sum_comm (s := range (2*n))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range (2*n))]
  apply sum_congr rfl
  intro j _
  simp [mul_ite,show i.val + j.val < 2*n by omega]

def totalSlack (a : Grid n R) (w h : ℕ → ℤ) :=
  ∑ i, ∑ j, ((w i.val + w j.val + h (i.val+j.val) : ℤ) : R) * a i j

omit [IsStrictOrderedRing R] in
theorem total_eq (a : Grid n R) (ha : Doubly a) (w h : ℕ → ℤ) :
    totalSlack a w h = (∑ i : Fin n, (w i.val : R)) + (∑ j : Fin n, (w j.val : R)) +
      ∑ s ∈ range (2*n), (h s : R) * ray a s := by
  simp only [totalSlack,Int.cast_add,add_mul,sum_add_distrib,fee_grid]
  have e : (∑ i, ∑ j, (w j.val : R) * a i j) = ∑ j : Fin n, (w j.val : R) := by
    rw [sum_comm]
    simp only [← mul_sum,ha.cols,mul_one]
  rw [e]
  simp only [← mul_sum,ha.rows,mul_one]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem total_zero {p : Perm n} {w h : ℕ → ℤ} (c : exposes p w h) :
    totalSlack (grid p : Grid n R) w h = 0 := by
  refine sum_eq_zero (fun i _ => sum_eq_zero (fun j _ => ?_))
  by_cases e : p i = j
  · rw [(c i j).2.mpr e,Int.cast_zero,zero_mul]
  · simp [grid,e]

theorem recover {p : Perm n} {w h : ℕ → ℤ} (c : exposes p w h)
    {a : Grid n R} (ha : Doubly a) (z : totalSlack a w h = 0) : a = grid p := by
  let g (i j : Fin n) := ((w i.val + w j.val + h (i.val+j.val) : ℤ) : R) * a i j
  have nn (i j : Fin n) : 0 ≤ g i j :=
    mul_nonneg (Int.cast_nonneg.mpr (c i j).1) (ha.nonneg i j)
  have off (i j : Fin n) (e : p i ≠ j) : a i j = 0 := by
    have u : ∑ j, g i j = 0 := (sum_eq_zero_iff_of_nonneg
      (fun k _ => sum_nonneg (fun l _ => nn k l))).mp z i (mem_univ _)
    have v := (sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp u j (mem_univ _)
    have pos : 0 < ((w i.val + w j.val + h (i.val+j.val) : ℤ) : R) :=
      Int.cast_pos.mpr (lt_of_le_of_ne (c i j).1 (Ne.symm (mt (c i j).2.mp e)))
    exact (mul_eq_zero.mp v).resolve_left pos.ne'
  funext i j
  by_cases e : p i = j
  · subst j
    rw [grid,if_pos rfl,← ha.rows i, sum_eq_single (p i)]
    · exact fun j _ h => off i j h.symm
    · simp
  · rw [grid,if_neg e,off _ _ e]

/-- The linear objective on the X-ray has a unique minimizer. -/
theorem exposed_doubly {p : Perm n} {w h : ℕ → ℤ} (c : exposes p w h)
    {a : Grid n R} (ha : Doubly a) (ne : a ≠ grid p) :
    (∑ s ∈ range (2*n), (h s : R) * ray (grid p : Grid n R) s) <
    (∑ s ∈ range (2*n), (h s : R) * ray a s) := by
  have pos : 0 < totalSlack a w h := by
    refine lt_of_le_of_ne (sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
      mul_nonneg (Int.cast_nonneg.mpr (c i j).1) (ha.nonneg i j)))) ?_
    exact fun e => ne (recover c ha e.symm)
  rw [← total_zero c,total_eq _ (doubly_grid _),total_eq _ ha] at pos
  exact lt_of_add_lt_add_left pos

theorem unique_doubly {m : ℕ} {a : Grid (4*m+1) R}
    (ha : Doubly a) (eq : ∀ s, ray a s = (xray (perm m) s : R)) : a = grid (perm m) := by
  by_contra h
  have lt := exposed_doubly (certificate m) ha h
  simp only [eq,ray_grid,lt_self_iff_false] at lt

end MathResearch.XRay
