import MathResearch.Skolem.Mirror
import MathResearch.Skolem.Product

/-!
# A paired Vandermonde determinant for signed arrangements
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

abbrev Pair (n : ℕ) := Fin n × Fin n
def pairs (n : ℕ) := univ.filter (fun e : Pair n => e.1 < e.2)

@[simp] theorem mem_pairs (i j : Fin n) : (i,j) ∈ pairs n ↔ i < j := by simp [pairs]

theorem prod_pairs {R : Type} [CommMonoid R] (f : Pair n → R) :
    ∏ e ∈ pairs n, f e = ∏ i, ∏ j, (if i < j then f (i,j) else 1) := by
  rw [pairs,prod_filter,← univ_product_univ,prod_product]

theorem prod_above {R : Type} [CommMonoid R] (f : Fin n → R) (i : Fin n) :
    ∏ j ∈ Ioi i, f j = ∏ j, (if i < j then f j else 1) := by
  have e : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  rw [e,prod_filter]

def node (k : Pos n) : L n :=
  X (slot k) (if (blockEquiv n).symm k |>.2 then -1 else 1)

@[simp] theorem node_left (i : Fin n) : node (left i) = X i (-1) := by
  rw [← block_left]
  simp only [node,slot,Equiv.symm_apply_apply,if_true]
@[simp] theorem node_right (i : Fin n) : node (right i) = X i 1 := by
  rw [← block_right]
  simp only [node,slot,Equiv.symm_apply_apply]
  rfl

def above (k l : Pos n) : L n := if k < l then node l - node k else 1
def A (e : Pair n) : L n := (U e.2 - U e.1)^2

theorem cross (i j : Fin n) :
    ((X j (-1) - X i (-1)) * (X j 1 - X i (-1))) *
    ((X j (-1) - X i 1) * (X j 1 - X i 1)) = A (i,j) := by
  have h (a : ℤ) (e : U i = X i a + X i (-a)) :
      (X j (-1) - X i a) * (X j 1 - X i a) = (U i - U j) * X i a := by
    calc
      _ = X j 1 * X j (-1) + (X i a - U j) * X i a := by unfold U symm; ring
      _ = (U i - U j) * X i a := by
        rw [e,X_cancel,← X_cancel i a]
        ring
  rw [h (-1) (by simp [U,symm,add_comm]),h 1 rfl,mul_mul_mul_comm,mul_comm (X i (-1)),
    X_cancel,mul_one]
  unfold A
  dsimp only
  ring

theorem block_factor (i j : Fin n) :
    (above (left i) (left j) * above (left i) (right j)) *
    (above (right i) (left j) * above (right i) (right j)) =
    (if i = j then diff i 1 else 1) * (if i < j then A (i,j) else 1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne,if_pos h,one_mul,← cross]
    simp only [above,if_pos (show left i < left j by simp only [Fin.lt_def,left]; omega),
      if_pos (show left i < right j by simp only [Fin.lt_def,left,right]; omega),
      if_pos (show right i < left j by simp only [Fin.lt_def,left,right]; omega),
      if_pos (show right i < right j by simp only [Fin.lt_def,right]; omega),node_left,node_right]
  · simp [above,show left i < right i by simp only [Fin.lt_def,left,right]; omega,
      show ¬right i < left i by simp only [Fin.lt_def,left,right]; omega,diff]
  · simp [above,h.ne',h.not_gt,show ¬left i < left j by simp only [Fin.lt_def,left]; omega,
      show ¬left i < right j by simp only [Fin.lt_def,left,right]; omega,
      show ¬right i < left j by simp only [Fin.lt_def,left,right]; omega,
      show ¬right i < right j by simp only [Fin.lt_def,right]; omega]

def outside (n : ℕ) : L n := ∏ i, diff i 1
def P (n : ℕ) : L n := outside n * ∏ e ∈ pairs n, A e

theorem paired_det (n : ℕ) : (Matrix.vandermonde (@node n)).det = P n := by
  rw [Matrix.det_vandermonde]
  simp only [prod_above]
  change ∏ i, ∏ j, @above n i j = _
  rw [prod_blocks,P,prod_pairs,outside,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_blocks,prod_blocks,← prod_mul_distrib]
  simp only [block_factor,prod_mul_distrib]
  simp

theorem term (σ : Arrange n) :
    ∏ k, node k ^ (σ k).val = AddMonoidAlgebra.single (dist σ) 1 := by
  rw [prod_blocks,← X_prod]
  apply prod_congr rfl
  intro i _
  rw [node_left,node_right,X_pow,X_pow,← X_add,dist]
  congr 1
  ring

theorem coeff_signed (d : Index n) :
    P n d = ∑ σ ∈ arrangements d, (Equiv.Perm.sign σ : ℤ) := by
  rw [← paired_det,← Matrix.det_transpose,Matrix.det_apply',cf_sum,arrangements,sum_filter]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply,term,cf_int,
    AddMonoidAlgebra.single_apply]
  simp

theorem count_mod {d : Index n} (h : hasEven d) :
    ((arrangements d).card : ZMod 4) = ((P n d : ℤ) : ZMod 4) := by
  rw [coeff_signed,Int.cast_sum,unsigned h]

end
end MathResearch.Skolem
