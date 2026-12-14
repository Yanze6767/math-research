import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
# Prime certificates for the odd counterexample

The constants belong to the counterexample in binomial/proof.pdf, page 1.
The Lucas test here is the primality test in Mathlib.NumberTheory.LucasPrimality.
The bases and small divisors are untrusted inputs, verified below.
-/

namespace MathResearch.Chung

abbrev N : ℕ := 10460353935
abbrev P : ℕ := 10460353873

private theorem prime217924039 : Nat.Prime 217924039 := by
  have h29 : Nat.Prime 29 := by norm_num
  have h417 : Nat.Prime 417479 := by norm_num
  apply lucas_primality _ 6
  · change (6 : ZMod 217924039) ^ (217924038 : ℕ) = 1
    reduce_mod_char
  · intro q hq h
    rw [show 217924039 - 1 = 2 * 3 * 3 * 29 * 417479 from rfl] at h
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h29,
      Nat.prime_dvd_prime_iff_eq hq h417] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;>
      norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

theorem primeP : Nat.Prime P := by
  unfold P
  apply lucas_primality _ 5
  · change (5 : ZMod 10460353873) ^ (10460353872 : ℕ) = 1
    reduce_mod_char
  · intro q hq h
    rw [show 10460353873 - 1 = 2 * 2 * 2 * 2 * 3 * 217924039 from rfl] at h
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq prime217924039, or_self] at h
    rcases h with (rfl | rfl) | rfl <;>
      norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

theorem prime16217603 : Nat.Prime 16217603 := by
  have h19 : Nat.Prime 19 := by norm_num
  have h426 : Nat.Prime 426779 := by norm_num
  apply lucas_primality _ 2
  · change (2 : ZMod 16217603) ^ (16217602 : ℕ) = 1
    reduce_mod_char
  · intro q hq h
    rw [show 16217603 - 1 = 2 * 19 * 426779 from rfl] at h
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq h19, Nat.prime_dvd_prime_iff_eq hq h426] at h
    rcases h with (rfl | rfl) | rfl <;>
      norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

/-- A nontrivial coprime splitting rules out every prime power. -/
theorem not_primePower_of_split {n a b : ℕ} (hn : a * b = n)
    (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) : ¬ IsPrimePow n := by
  intro h
  obtain ⟨p,k,hp,_,hk⟩ := (isPrimePow_nat_iff n).mp h
  have da : a ∣ p ^ k := hk.symm ▸ (hn ▸ Nat.dvd_mul_right a b : a ∣ n)
  have db : b ∣ p ^ k := hk.symm ▸ (hn ▸ Nat.dvd_mul_left b a : b ∣ n)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp da
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp db
  have hpa : p ∣ a := by
    rw [hi]
    cases i with
    | zero => simp [hi] at ha
    | succ i => exact dvd_pow_self _ (Nat.succ_ne_zero _)
  have hpb : p ∣ b := by
    rw [hj]
    cases j with
    | zero => simp [hj] at hb
    | succ j => exact dvd_pow_self _ (Nat.succ_ne_zero _)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hpb⟩) hc


-- At index i the list gives a complete primary factor of P + 1 + i.
private def parts : List ℕ :=
  [2, 3, 4, 1531, 2, 19, 8, 3, 2, 7, 4, 5, 2, 9, 32, 457, 2, 13, 4,
   3, 2, 5, 8, 7, 2, 3, 4, 31, 2, 41, 16, 27, 2, 211, 4, 8641, 2,
   3, 8, 631, 2, 5, 4, 3, 2, 107, 128, 12799, 2, 9, 4, 25, 2, 46853,
   8, 3, 2, 23, 4, 757, 2, 3]

private theorem gapData : ∀ i : Fin 62,
    let a := parts[i.val]?.getD 0
    let n := P + 1 + i.val
    let b := n / a
    a * b = n ∧ 1 < a ∧ 1 < b ∧ a.Coprime b := by
  decide

theorem gap {n : ℕ} (h₁ : P < n) (h₂ : n ≤ N) : ¬ IsPrimePow n := by
  let i : Fin 62 := ⟨n - (P + 1), by unfold N P at *; omega⟩
  have he : n = P + 1 + i.val := by dsimp [i]; omega
  rw [he]
  obtain ⟨hm,ha,hb,hc⟩ := gapData i
  exact not_primePower_of_split hm ha hb hc

theorem notPrimePowerN : ¬ IsPrimePow N := gap (by decide) le_rfl

theorem largest {m : ℕ} (hm : IsPrimePow m) (hle : m ≤ N) : m ≤ P :=
  le_of_not_gt fun h => gap h hle hm

end MathResearch.Chung
