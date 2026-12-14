import MathResearch.Band
import MathResearch.Primes

/-!
# Refutation of Chung's Conjecture 5.2

The candidate N, the band, and the five witnesses come from page 1 of the
accompanying binomial note. The proof uses mathlib's Kummer formula,
Nat.factorization_choose. It never expands the central binomial coefficients.
-/

namespace MathResearch.Chung

private theorem np_le : P ≤ N := by decide

private theorem admissible64 : Eligible N P 64 := by
  unfold Eligible
  decide

private theorem carry {k n d : ℕ} (hkn : k ≤ n) (h : n % d < k % d) :
    d ≤ k % d + (n-k) % d := by
  by_contra! he
  have hm := Nat.add_mod k (n-k) d
  rw [Nat.add_sub_of_le hkn, Nat.mod_eq_of_lt he] at hm
  omega

private theorem avoid {k d : ℕ} (hc : k.Coprime N) (hd : d ∣ N) (hne : d ≠ 1) :
    ¬ d ∣ k := by
  intro h
  have hg := Nat.dvd_gcd h hd
  rw [hc.gcd_eq_one, Nat.dvd_one] at hg
  exact hne hg

/-- Beyond the units digit, either position 6 or position 21 registers a carry. -/
private theorem extra {k : ℕ} (hk : Eligible N P k) :
    N % 729 < k % 729 ∨ N % 10460353203 < k % 10460353203 := by
  obtain ⟨h₁,h₂,hc⟩ := hk
  have h3 : ¬ 3 ∣ k := avoid hc (by decide) (by decide)
  have h5 : ¬ 5 ∣ k := avoid hc (by decide) (by decide)
  have h43 : ¬ 43 ∣ k := avoid hc (by decide) (by decide)
  change 62 < k at h₁
  change k < 10460353873 at h₂
  change 3 < k % 729 ∨ 732 < k % 10460353203
  by_contra! he
  have hk' : k ≤ 732 ∨ (10460353203 ≤ k ∧ k ≤ 10460353935) := by omega
  rcases hk' with h | h
  · have : 729 ≤ k := by omega
    omega
  · have : k ≤ 10460353206 := by omega
    omega

theorem nine_dvd : 9 ∣ G N P := by
  apply dvd_G
  intro k hk
  have hkn := hk.2.1.le.trans np_le
  have h3 : ¬ 3 ∣ k := avoid hk.2.2 (by decide) (by decide)
  have c1 : N % 3 < k % 3 := by
    change 0 < k % 3
    omega
  rcases extra hk with h | h
  · exact two_carries (i:=1) (j:=6) (b:=22) Nat.prime_three hkn
      (by decide) (by decide) (by decide) (by decide)
      (carry hkn c1) (carry hkn h) (by decide)
  · exact two_carries (i:=1) (j:=21) (b:=22) Nat.prime_three hkn
      (by decide) (by decide) (by decide) (by decide)
      (carry hkn c1) (carry hkn h) (by decide)

theorem isLargestP : IsLargest N P 1 := by
  unfold IsLargest
  rw [pow_one]
  exact ⟨primeP, Nat.one_pos, np_le, fun _ => largest⟩

theorem refutation : ¬ Conjecture52 := by
  intro h
  have he := h N P 1 (by decide) ⟨5230176967, rfl⟩ notPrimePowerN isLargestP
  rw [pow_one] at he
  have h9 := nine_dvd
  rw [he] at h9
  exact (by decide : ¬ 9 ∣ N * P) h9

private theorem lower : 3*N*P ∣ G N P := by
  have hn : N ∣ G N P := by
    apply dvd_G
    intro k hk
    exact index_dvd (by decide) (lt_of_le_of_lt (Nat.zero_le _) hk.1) hk.2.2
  have h₁ : N / 3 ∣ G N P := dvd_trans (by decide : N / 3 ∣ N) hn
  have h₂ : 9 * (N / 3) ∣ G N P :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) nine_dvd h₁
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : (3*N).Coprime P) h₂ (top_prime_dvd primeP np_le)

/-- All primes other than the five displayed factors admit zero-carry witnesses. -/
private theorem other_prime {q : ℕ} (hq : q.Prime) (hne : q ≠ P) (hd : ¬q ∣ N) :
    (G N P).factorization q = 0 := by
  by_cases hle : q ≤ N
  · let i := Nat.log q N
    let t := q ^ i
    have hi : 0 < i := Nat.log_pos hq.one_lt hle
    have ht : t ≤ N := Nat.pow_log_le_self q (by decide)
    have hqt : q ≤ t := Nat.le_self_pow hi.ne' q
    have htP : t ≤ P := largest
      ((isPrimePow_nat_iff t).mpr ⟨q, i, hq, hi, rfl⟩) ht
    have htne : t ≠ P := by
      intro he
      have hdiv : q ∣ t := dvd_pow_self _ hi.ne'
      rw [he] at hdiv
      exact hne ((Nat.prime_dvd_prime_iff_eq hq primeP).mp hdiv)
    have hlow : N-P < t := by
      by_contra! hs
      have htop : N < t * q := by
        simpa only [pow_succ] using Nat.lt_pow_succ_log_self hq.one_lt N
      have hbound := Nat.mul_le_mul hs (hqt.trans hs)
      exact (by decide : ¬ N < (N-P)*(N-P)) (htop.trans_le hbound)
    have hk : Eligible N P t :=
      ⟨hlow,lt_of_le_of_ne htP htne, (hq.coprime_pow_of_not_dvd hd).symm⟩
    exact Nat.eq_zero_of_le_zero ((witness_bound np_le hk).trans_eq
      (top_digit hq (by decide : N ≠ 0)))
  · exact Nat.eq_zero_of_le_zero ((witness_bound np_le admissible64).trans_eq
      (Nat.factorization_choose_eq_zero_of_lt (lt_of_not_ge hle)))

private theorem check_factor {q k b a : ℕ} (hq : q.Prime)
    (hk : Eligible N P k) (hb : N < q ^ b)
    (hc : ((Finset.Ico 1 b).filter
      (fun i => q ^ i ≤ k % q ^ i + (N-k) % q ^ i)).card ≤ a)
    (hd : q ^ a ∣ 3*N*P) :
    (G N P).factorization q ≤ (3*N*P).factorization q := by
  apply (witness_bound np_le hk).trans
  rw [Nat.factorization_choose hq (hk.2.1.le.trans np_le)
    ((Nat.log_lt_iff_lt_pow hq.one_lt (by decide : N ≠ 0)).mpr hb)]
  exact hc.trans ((hq.pow_dvd_iff_le_factorization (by decide : 3*N*P ≠ 0)).mp hd)

private theorem upper : G N P ∣ 3*N*P := by
  apply (Nat.factorization_le_iff_dvd (G_ne_zero np_le admissible64) (by decide)).mp
  intro q
  by_cases hq : q.Prime
  · by_cases he : q = P
    · subst q
      exact check_factor (b:=2) (a:=1) primeP admissible64 (by decide) (by decide) (by decide)
    by_cases hd : q ∣ N
    · have p5 : Nat.Prime 5 := by decide
      have p43 : Nat.Prime 43 := by decide
      rw [show N = 3 * 5 * 43 * 16217603 from rfl] at hd
      simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
        Nat.prime_dvd_prime_iff_eq hq p5,Nat.prime_dvd_prime_iff_eq hq p43,
        Nat.prime_dvd_prime_iff_eq hq prime16217603] at hd
      rcases hd with ((rfl | rfl) | rfl) | rfl
      · exact check_factor (b:=22) (a:=2) (k:=244) hq (by unfold Eligible; decide)
          (by decide) (by decide) (by decide)
      · exact check_factor (b:=15) (a:=1) (k:=127) hq (by unfold Eligible; decide)
          (by decide) (by decide) (by decide)
      · exact check_factor (b:=7) (a:=1) hq admissible64 (by decide) (by decide) (by decide)
      · exact check_factor (b:=2) (a:=1) hq admissible64 (by decide) (by decide) (by decide)
    · rw [other_prime hq he hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_non_prime _ hq]
    exact Nat.zero_le _

theorem exact_gcd : G N P = 3*N*P := Nat.dvd_antisymm upper lower

theorem numerical_gcd : G 10460353935 10460353873 = 328257011390784120765 := exact_gcd

end MathResearch.Chung
