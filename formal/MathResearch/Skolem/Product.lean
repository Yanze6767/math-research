import MathResearch.Skolem.Laurent

/-!
# Coefficients of products in distinct variables
-/

namespace MathResearch.Skolem

open Finset

noncomputable section

variable {n : ℕ}

def supported (S : Finset (Fin n)) (x : Index n) := ∀ i ∉ S, x i = 0

instance decSupported (S : Finset (Fin n)) (x : Index n) : Decidable (supported S x) := by
  unfold supported
  infer_instance

theorem support_sub {i : Fin n} {S : Finset (Fin n)} (h : i ∉ S) (x : Index n) (a : ℤ) :
    supported S (x-axis i a) ↔ supported (insert i S) x ∧ x i = a := by
  constructor
  · intro e
    refine ⟨?_,?_⟩
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simpa [axis_other _ _ _ hj.1] using e j hj.2
    · simpa [sub_eq_zero] using e i h
  · rintro ⟨f,e⟩ j hj
    by_cases ne : j = i
    · simp [ne,e]
    · have a := f j (by simp [hj,ne])
      simp [a,axis_other _ _ _ ne]

def difference (a x : ℤ) : ℤ := (if x = a then 1 else 0) - (if x = -a then 1 else 0)

theorem supported_prod (S : Finset (Fin n)) (r x : Index n) :
    (∏ i ∈ S, diff i (r i)) x =
      if supported S x then ∏ i ∈ S, difference (r i) (x i) else 0 := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have eq : supported ∅ x ↔ 0 = x := by simp [supported,funext_iff,eq_comm]
    simp [cf_one,eq]
  | @insert i S hi ih =>
    have e (a : ℤ) :
        (∏ j ∈ S, difference (r j) ((x-axis i a) j)) =
          ∏ j ∈ S, difference (r j) (x j) := by
      apply prod_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl;contradiction
      simp [axis_other _ _ _ ne]
    rw [prod_insert hi,cf_diff,← sub_neg_eq_add,← axis_neg,ih,ih]
    simp only [support_sub hi,e,prod_insert hi]
    by_cases yes : supported (insert i S) x
    · simp only [yes,true_and,if_true,difference,sub_mul,ite_mul,one_mul,zero_mul]
    · simp [yes]

theorem diff_prod (r x : Index n) :
    (∏ i, diff i (r i)) x = ∏ i, difference (r i) (x i) := by
  rw [supported_prod,if_pos]
  simp [supported]

theorem X_prod (r : Index n) :
    (∏ i, X i (r i)) = AddMonoidAlgebra.single r 1 := by
  have a (S : Finset (Fin n)) :
      ∏ i ∈ S, X i (r i) = AddMonoidAlgebra.single (∑ i ∈ S, axis i (r i)) 1 := by
    induction S using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert i S hi ih =>
      rw [prod_insert hi,ih,X,AddMonoidAlgebra.single_mul_single,one_mul,sum_insert hi]
  have e : ∑ i, axis i (r i) = r := by
    funext k
    simp [sum_apply,axis]
  rw [a,e]

end
end MathResearch.Skolem
