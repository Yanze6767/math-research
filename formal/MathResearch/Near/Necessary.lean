import MathResearch.Near.Words

/-!
# Parity and the four small exceptions in the two-defect problem
-/

namespace MathResearch.Near

open Skolem Finset

def parity (n a b : ℕ) := (a+b)%2 = (n/2)%2
def exceptional (n a b : ℕ) :=
  a = 1 ∧ ((b = 2 ∧ (n = 3 ∨ n = 6)) ∨ (b = 3 ∧ (n = 4 ∨ n = 5)))

theorem parity_iff (n a b : ℕ) :
    parity n a b ↔
      ((n%4 = 0 ∨ n%4 = 1) ∧ a%2 = b%2) ∨
      ((n%4 = 2 ∨ n%4 = 3) ∧ a%2 ≠ b%2) := by
  unfold parity
  omega

variable {k n a b : ℕ}

theorem sum_parity (σ : Arrange k) :
    (∑ i, dist σ i)%2 = (k:ℤ)%2 := by
  have eq : (∑ i, dist σ i) + 2 * ∑ i : Fin k, ((σ (left i)).val:ℤ) =
      ∑ j : Pos k, (j.val:ℤ) := by
    rw [← Equiv.sum_comp σ,sum_blocks,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold dist
    omega
  have eq' : (∑ j : Pos k, (j.val:ℤ)) = 4 * (∑ i : Fin k, (i.val:ℤ)) + k := by
    rw [sum_blocks,mul_sum,show (k:ℤ) = ∑ _ : Fin k, (1:ℤ) by simp,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [left,right]
    omega
  omega

/-- Compare every pair with a point at k, regardless of which side
of the point its two endpoints occupy. -/
theorem sum_bound (σ : Arrange k) :
    (∑ i, dist σ i) ≤ ∑ j : Pos k, |(j.val:ℤ)-k| := by
  rw [← Equiv.sum_comp σ,sum_blocks]
  apply sum_le_sum
  intro i _
  unfold dist
  have p := neg_le_abs (((σ (left i)).val:ℤ)-k)
  have q := le_abs_self (((σ (right i)).val:ℤ)-k)
  omega

theorem triangle (n : ℕ) :
    2 * (∑ i ∈ Icc (1:ℤ) n, i) = (n:ℤ)*(n+1) := by
  rw [Int.Icc_eq_finset_map,sum_map]
  simp only [Int.toNat_natCast,show (n:ℤ)+1-1 = n by omega,
    Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply]
  rw [sum_add_distrib,sum_const,card_range,← Nat.cast_sum]
  have e := congrArg (fun a : ℕ => (a:ℤ)) (sum_range_id_mul_two n)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at e
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,Nat.cast_succ] at e
    simp only [nsmul_eq_mul,Nat.cast_succ]
    linarith

theorem double_sum (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    2 * (∑ i ∈ lengths n a b, i) + 2*((a:ℤ)+b) = (n:ℤ)*(n+1) := by
  have sub : ({(a:ℤ),(b:ℤ)} : Finset ℤ) ⊆ Icc 1 (n:ℤ) := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rw [mem_Icc]
    omega
  have e := sum_sdiff (f := id) sub
  rw [sum_pair (by omega)] at e
  rw [← mul_add,lengths,← triangle]
  exact congrArg (fun x : ℤ => 2*x) e

theorem sum_mod_four (n : ℕ) :
    ((n:ℤ)*(n+1))%4 = (2*(n:ℤ)+2*((n:ℤ)/2))%4 := by
  rw [Int.mul_emod]
  have : (n:ℤ)%4 = 0 ∨ (n:ℤ)%4 = 1 ∨ (n:ℤ)%4 = 2 ∨ (n:ℤ)%4 = 3 := by omega
  rcases this with a|a|a|a <;> rw [a] <;> omega

theorem necessary (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n)
    (h : solvable n a b) : parity n a b ∧ ¬exceptional n a b := by
  obtain ⟨w,hw,eq⟩ := h
  have hD := support_set hw
  rw [eq] at hD
  obtain ⟨d,hd⟩ := choose_list hD
  rw [← hd] at hD eq
  obtain ⟨σ,hσ,_⟩ := decode_surj hD ((mem_bucket _ _).mpr ⟨hw,eq⟩)
  have sum : (∑ i ∈ lengths n a b, i) = ∑ i, dist σ i := by
    rw [← hd,hσ,shape,sum_image (distinct hD).injOn]
  have val := double_sum ha hab hb
  rw [sum] at val
  constructor
  · have a1 := sum_parity σ
    have a2 := sum_mod_four n
    unfold parity
    omega
  · have bd := sum_bound σ
    rintro ⟨rfl,(⟨rfl,h|h⟩|⟨rfl,h|h⟩)⟩ <;> subst n <;>
      norm_num [Pos,Fin.sum_univ_succ] at bd val <;> omega

end MathResearch.Near
