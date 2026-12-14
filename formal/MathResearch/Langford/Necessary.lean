import MathResearch.Langford.Words
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The exact parity and total distance tests
-/

namespace MathResearch.Langford

open Skolem Finset
variable {a n r : ℕ}

theorem sum_distances (hr : r ≤ n) :
    2 * (∑ i ∈ lengths a n r, i) =
      2*(n:ℤ)*a + (n:ℤ)*(n+1) - 2*r := by
  have hh : (a:ℤ)+r ∈ Icc (a:ℤ) (a+n) := by rw [mem_Icc]; omega
  have e := sum_erase_add _ (fun x : ℤ => x) hh
  change (∑ i ∈ lengths a n r, i) + (a+r:ℤ) = _ at e
  rw [Int.Icc_eq_finset_map,sum_map] at e
  simp only [show (a:ℤ)+n+1-a = ↑(n+1) by omega, Int.toNat_natCast,
    Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  have ht := congrArg (fun x : ℕ => (x:ℤ)) (sum_range_id_mul_two (n+1))
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_one,Nat.cast_sum] at ht e
  linarith

theorem abs_sum (n : ℕ) : (∑ i : Pos n, |(i.val:ℤ) - n|) = (n:ℤ)*n := by
  unfold Pos
  rw [two_mul,Fin.sum_univ_add,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, (n:ℤ) := by
      refine sum_congr rfl (fun i _ => ?_)
      simp only [Fin.coe_castAdd,show (Fin.natAdd n i).val = n + i.val from rfl,Nat.cast_add]
      rw [abs_of_nonpos (by omega : (i.val:ℤ) - n ≤ 0),
        abs_of_nonneg (by omega : 0 ≤ (n:ℤ)+i.val-n)]
      omega
    _ = _ := by simp

theorem parity_iff (hr : r ≤ n) :
    parity a n r ↔ (∑ i ∈ lengths a n r, i)%2 = (n:ℤ)%2 := by
  have e := sum_distances (a := a) hr
  have m := Near.sum_mod_four n
  have p : ((n:ℤ)*a)%2 = (if n%2 = 0 then 0 else (a:ℤ)%2) := by
    rw [Int.mul_emod]
    split
    · rw [show (n:ℤ)%2 = 0 by omega]
      simp
    · rw [show (n:ℤ)%2 = 1 by omega]
      simp
  rw [mul_assoc] at e
  unfold parity
  split <;> omega

theorem density_iff (hn : 0 < n) (hr : r ≤ n) :
    density a n r ↔ (∑ i ∈ lengths a n r, i) ≤ (n:ℤ)*n := by
  have e := sum_distances (a := a) hr
  unfold density
  constructor
  · rintro (h|⟨h,k⟩|⟨h,k⟩)
    · nlinarith [mul_nonneg (by omega : 0 ≤ (n:ℤ)-2*a-1) (by omega : 0 ≤ (n:ℤ))]
    · nlinarith [congrArg (fun x : ℕ => (x:ℤ)) h]
    · nlinarith [congrArg (fun x : ℕ => (x:ℤ)) h]
  · intro le
    by_cases u : (n:ℤ)+1 < 2*a
    · have v := mul_pos (by omega : 0 < 2*(a:ℤ)-n-1) (by omega : 0 < (n:ℤ))
      exfalso
      nlinarith
    by_cases ha : 2*a < n
    · exact Or.inl ha
    by_cases hb : 2*a = n
    · exact Or.inr (Or.inl ⟨hb,by nlinarith⟩)
    have : 2*(a:ℤ) = n+1 := by omega
    have : (r:ℤ) = n := by nlinarith
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem necessary (hn : 0 < n) (hr : r ≤ n) (h : existsWord a n r) :
    parity a n r ∧ density a n r := by
  obtain ⟨w,hw,eq⟩ := h
  have hD := support_set hw
  rw [eq] at hD
  obtain ⟨d,hd⟩ := choose_list hD
  rw [← hd] at hD eq
  obtain ⟨σ,hσ,_⟩ := decode_surj hD ((mem_bucket _ _).mpr ⟨hw,eq⟩)
  have sum : (∑ i ∈ lengths a n r, i) = ∑ i, dist σ i := by
    rw [← hd,hσ,shape,sum_image (distinct hD).injOn]
  rw [parity_iff hr,density_iff hn hr,sum,← abs_sum]
  exact ⟨Near.sum_parity σ, Near.sum_bound σ⟩

end MathResearch.Langford
