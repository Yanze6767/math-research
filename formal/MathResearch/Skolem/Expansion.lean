import MathResearch.Skolem.Paired

/-!
# Expansion to first order in 2
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

/-- Only one factor at a time can use a term divisible by two. -/
theorem first_order {ι R : Type} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a b c : ι → R) (h : ∀ i, a i = b i + 2*c i) :
    ∃ z : R, ∏ e ∈ s, a e = ∏ e ∈ s, b e +
      2*(∑ e ∈ s, c e * ∏ f ∈ s.erase e, b f) + 4*z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    have e :
        (∑ e ∈ s, c e * ∏ f ∈ (insert i s).erase e, b f) =
        b i * (∑ e ∈ s, c e * ∏ f ∈ s.erase e, b f) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have ne : i ≠ j := by rintro rfl; contradiction
      rw [erase_insert_of_ne ne,prod_insert (by simp [hi])]
      ring
    refine ⟨a i * z + c i * ∑ j ∈ s, c j * ∏ f ∈ s.erase j, b f, ?_⟩
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi,e,hz,h i]
    ring

def B (e : Pair n) := V e.2 - V e.1
def C (e : Pair n) := V e.1 + 2 - U e.1 * U e.2

theorem expand_A (e : Pair n) : A e = B e + 2 * C e := by
  unfold A B C
  rw [sub_sq,U_sq,U_sq]
  ring

def base (s : Finset (Pair n)) := outside n * ∏ e ∈ s, B e
def full (n : ℕ) := base (pairs n)
def deleted (e : Pair n) := base ((pairs n).erase e)
def Q (e : Pair n) := (U e.1 * U e.2) * deleted e

theorem expand_P (n : ℕ) :
    ∃ z : L n, P n = full n + 2*(∑ e ∈ pairs n, C e * deleted e) + 4*z := by
  obtain ⟨z,hz⟩ := first_order (pairs n) A B C expand_A
  refine ⟨outside n * z, ?_⟩
  have eq : (∑ e ∈ pairs n, C e * deleted e) =
       outside n * ∑ e ∈ pairs n, C e * ∏ f ∈ (pairs n).erase e, B f := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    unfold deleted base
    ring
  rw [P,eq,hz,full,base]
  ring

theorem base_insert {i : Pair n} {s : Finset (Pair n)} (h : i ∉ s) :
    base (insert i s) = B i * base s := by rw [base,prod_insert h,base,mul_left_comm]

theorem restore {e : Pair n} (he : e ∈ pairs n) :
    B e * Q e = (U e.1 * U e.2) * full n := by
  rw [Q,deleted,mul_left_comm,← base_insert (notMem_erase e (pairs n)),insert_erase he,full]

theorem cf_two (p : L n) (x : Index n) : (2*p) x = 2*p x := by
  simpa using cf_int 2 p x

theorem cf_four (p : L n) (x : Index n) : (4*p) x = 4*p x := by
  simpa using cf_int 4 p x

end
end MathResearch.Skolem
