import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum

/-!
# The central gcd

Definitions from C.-L. Chung, arXiv:2612.11603v1, pp. 2–3 and Conjecture 5.2.
Use the largest prime power as an explicit argument, with its maximality
stated separately. This avoids computing a maximum over billions of numbers.
-/

namespace MathResearch.Chung

open Finset

def IsLargest (n p e : ℕ) : Prop :=
  p.Prime ∧ 0 < e ∧ p ^ e ≤ n ∧ ∀ m : ℕ, IsPrimePow m → m ≤ n → m ≤ p ^ e

def Eligible (n u k : ℕ) : Prop := n - u < k ∧ k < u ∧ k.Coprime n

def band (n u : ℕ) : Finset ℕ :=
  (range u).filter (fun k => n - u < k ∧ k.Coprime n)

def G (n u : ℕ) : ℕ := (band n u).gcd (Nat.choose n)

def Conjecture52 : Prop :=
  ∀ n p e : ℕ, 2 < n → Odd n → ¬ IsPrimePow n → IsLargest n p e → G n (p ^ e) = n * p

theorem mem_band {n u k : ℕ} : k ∈ band n u ↔ Eligible n u k := by
  simp only [band, Finset.mem_filter, Finset.mem_range, Eligible]
  tauto

theorem G_dvd {n u k : ℕ} (hk : Eligible n u k) : G n u ∣ n.choose k :=
  Finset.gcd_dvd (f := Nat.choose n) (mem_band.mpr hk)

theorem dvd_G {n u m : ℕ} (h : ∀ k : ℕ, Eligible n u k → m ∣ n.choose k) : m ∣ G n u :=
  Finset.dvd_gcd fun k hk => h k (mem_band.mp hk)

theorem G_ne_zero {n u k : ℕ} (hu : u ≤ n) (hk : Eligible n u k) : G n u ≠ 0 :=
  Finset.gcd_ne_zero_iff.mpr ⟨k, mem_band.mpr hk, (Nat.choose_pos (hk.2.1.le.trans hu)).ne'⟩

theorem index_dvd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : k.Coprime n) :
    n ∣ n.choose k := by
  apply hc.symm.dvd_of_dvd_mul_right
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      rw [← Nat.succ_mul_choose_eq]
      exact dvd_mul_right _ _

theorem top_prime_dvd {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) : p ∣ G n p := by
  apply dvd_G
  intro k hk
  obtain ⟨h₁, h₂, _⟩ := hk
  exact hp.dvd_choose h₂ (by omega) hle

/-- Valuations of the central gcd can be bounded by a single admissible index. -/
theorem witness_bound {n u k q : ℕ} (hu : u ≤ n) (hk : Eligible n u k) :
    (G n u).factorization q ≤ (n.choose k).factorization q :=
  Nat.factorization_le_factorization_of_dvd_right (G_dvd hk) (G_ne_zero hu hk)
    (Nat.choose_pos (hk.2.1.le.trans hu)).ne'

/-- Kummer's count vanishes at a full highest-position unit. -/
theorem top_digit {n q : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    (n.choose (q ^ Nat.log q n)).factorization q = 0 := by
  rw [Nat.factorization_choose hq (Nat.pow_log_le_self q hn) (Nat.lt_succ_self _)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
  have hi' : i ≤ Nat.log q n := Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2
  rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow q hi'), zero_add] at hd
  exact (Nat.mod_lt _ (pow_pos hq.pos i)).not_ge hd

/-- Only two specified carries are needed for a lower bound. -/
theorem two_carries {n k q i j b : ℕ} (hq : q.Prime) (hkn : k ≤ n)
    (hb : n < q ^ b) (hi : 1 ≤ i) (hij : i < j) (hj : j < b)
    (ci : q ^ i ≤ k % q ^ i + (n-k) % q ^ i)
    (cj : q ^ j ≤ k % q ^ j + (n-k) % q ^ j) (hn : n ≠ 0) :
    q ^ 2 ∣ n.choose k := by
  rw [hq.pow_dvd_iff_le_factorization (Nat.choose_pos hkn).ne',
    Nat.factorization_choose hq hkn ((Nat.log_lt_iff_lt_pow hq.one_lt hn).mpr hb)]
  calc
    2 = ({i,j} : Finset ℕ).card := by simp [hij.ne]
    _ ≤ _ := Finset.card_le_card (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, hij.trans hj⟩, ci⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.trans hij.le, hj⟩, cj⟩)

end MathResearch.Chung
