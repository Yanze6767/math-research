import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-!
# Integral Laurent polynomials in one variable per distance
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
abbrev Index (n : ℕ) := Fin n → ℤ
abbrev L (n : ℕ) := AddMonoidAlgebra ℤ (Index n)

variable {n : ℕ} (i j : Fin n) (a b : ℤ)

def axis : Index n := fun k => if k = i then a else 0
def X : L n := AddMonoidAlgebra.single (axis i a) 1
def diff : L n := X i a - X i (-a)
def symm : L n := X i a + X i (-a)
def U : L n := symm i 1
def V : L n := symm i 2

@[simp] theorem axis_same : axis i a i = a := if_pos rfl
theorem axis_other (h : j ≠ i) : axis i a j = 0 := if_neg h

@[simp] theorem axis_zero : axis i 0 = 0 := by funext k; simp [axis]
theorem axis_add : axis i (a+b) = axis i a + axis i b := by
  funext k
  by_cases h : k = i <;> simp [axis,h]
@[simp] theorem axis_neg : axis i (-a) = -axis i a := by
  funext k
  by_cases h : k = i <;> simp [axis,h]

theorem X_add : X i (a+b) = X i a * X i b := by
  simp only [X,AddMonoidAlgebra.single_mul_single,axis_add,one_mul]

@[simp] theorem X_zero : X i 0 = 1 := by
  simp [X,AddMonoidAlgebra.one_def]

@[simp] theorem X_cancel : X i a * X i (-a) = 1 := by rw [← X_add,add_neg_cancel,X_zero]

theorem X_pow (m : ℕ) : (X i a)^m = X i (m*a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,← X_add,Nat.cast_succ,add_mul,one_mul]

theorem U_sq : U i ^ 2 = V i + 2 := by
  unfold U V symm
  rw [add_sq,sq,sq,mul_assoc 2,X_cancel,mul_one,← X_add,← X_add]
  norm_num
  ring

@[simp] theorem cf_add (p q : L n) (x : Index n) : (p+q) x = p x + q x := rfl
@[simp] theorem cf_sub (p q : L n) (x : Index n) : (p-q) x = p x - q x := rfl
@[simp] theorem cf_neg (p : L n) (x : Index n) : (-p) x = -p x := rfl
@[simp] theorem cf_zero (x : Index n) : (0 : L n) x = 0 := rfl

theorem cf_one (x : Index n) : (1 : L n) x = if 0 = x then 1 else 0 := by
  classical
  rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply]

@[simp] theorem cf_sum {ι : Type} (s : Finset ι) (f : ι → L n) (x : Index n) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [sum_insert h,ih]

theorem cf_X (p : L n) (x : Index n) :
    (X i a * p) x = p (x-axis i a) := by
  rw [X,AddMonoidAlgebra.single_mul_apply,one_mul,add_comm,sub_eq_add_neg]

theorem cf_symm (p : L n) (x : Index n) :
    (symm i a * p) x = p (x-axis i a) + p (x+axis i a) := by
  rw [symm,add_mul,cf_add,cf_X,cf_X,axis_neg,sub_neg_eq_add]

theorem cf_diff (p : L n) (x : Index n) :
    (diff i a * p) x = p (x-axis i a) - p (x+axis i a) := by
  rw [diff,sub_mul,cf_sub,cf_X,cf_X,axis_neg,sub_neg_eq_add]

theorem cf_int (p : L n) (x : Index n) : ((a : L n)*p) x = a * p x := by
  rw [← zsmul_eq_mul,AddMonoidAlgebra.coeff_smul,zsmul_eq_mul,Int.cast_id]

end
end MathResearch.Skolem
