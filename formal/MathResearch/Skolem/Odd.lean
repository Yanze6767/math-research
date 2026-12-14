import MathResearch.Skolem.Expansion

/-!
# A monic polynomial basis for positive odd distances
-/

namespace MathResearch.Skolem

open Finset

noncomputable section

def D {R : Type} [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.X + Polynomial.C 1
  | m+2 => Polynomial.X * D (m+1) - D m

theorem D_basis (R : Type) [CommRing R] [Nontrivial R] (k : ℕ) :
    (D k : Polynomial R).Monic ∧ (D k : Polynomial R).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [D]
  | one => exact ⟨Polynomial.monic_X_add_C _,Polynomial.natDegree_X_add_C _⟩
  | more k hk hk' =>
    have m := Polynomial.monic_X.mul hk'.1
    have h : (Polynomial.X * D (k+1) : Polynomial R).natDegree = k+2 := by
      rw [Polynomial.natDegree_X_mul hk'.1.ne_zero,hk'.2]
    have lt : (D k : Polynomial R).natDegree < (Polynomial.X * D (k+1) : Polynomial R).natDegree := by
      rw [hk.2,h]
      omega
    rw [D]
    exact ⟨m.sub_of_left (Polynomial.degree_lt_degree lt),
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt lt).trans h⟩

variable {n : ℕ}

theorem V_diff (i : Fin n) (a : ℤ) :
    V i * diff i a = diff i (a+2) + diff i (a-2) := by
  unfold V symm diff
  simp only [add_mul,mul_sub,← X_add,show 2+a = a+2 by omega,show 2+ -a = -(a-2) by omega,
    show -2+a = a-2 by omega,show -2+ -a = -(a+2) by omega]
  ring

theorem D_eval (i : Fin n) (k : ℕ) :
    diff i 1 * Polynomial.eval (V i) (D k) = diff i (2*(k:ℤ)+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [D]
  | one =>
    have h : diff i (-1) = -diff i 1 := by simp [diff]
    simp only [D,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,mul_add,mul_one,
      mul_comm (diff i 1) (V i),V_diff]
    norm_num
    rw [h]
    ring
  | more k hk hk' =>
    rw [D,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,mul_sub,
      mul_left_comm,hk',hk,V_diff]
    push_cast
    rw [show (2:ℤ)*(k+1)+1+2 = 2*(k+2)+1 by ring,
      show (2:ℤ)*(k+1)+1-2 = 2*k+1 by ring,add_sub_cancel_right]

theorem full_det (n : ℕ) :
    full n = (Matrix.of (fun i j : Fin n => diff i (oddList n j))).det := by
  have det : (Matrix.vandermonde (@V n)).det = ∏ e ∈ pairs n, B e := by
    rw [Matrix.det_vandermonde,prod_pairs]
    simp only [prod_above,B]
  rw [full,base,← det,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde V (fun i => D i.val)
      (fun i => (D_basis (L n) i.val).2) (fun i => (D_basis (L n) i.val).1),outside,
    ← Matrix.det_transpose,← Matrix.det_mul_row,← Matrix.det_transpose]
  congr 1
  ext i j
  simp [D_eval,oddList]

theorem cf_full (d : Index n) :
    full n d = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      ∏ i, difference (oddList n (σ i)) (d i) := by
  rw [full_det,← Matrix.det_transpose,Matrix.det_apply',cf_sum]
  apply sum_congr rfl
  intro σ _
  rw [cf_int]
  simp only [Matrix.transpose_apply,Matrix.of_apply,diff_prod (fun i => oddList n (σ i))]

end
end MathResearch.Skolem
