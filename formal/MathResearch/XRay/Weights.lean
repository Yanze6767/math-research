import MathResearch.XRay.Family

/-!
# An explicit separating linear functional
-/

namespace MathResearch.XRay

open Finset

def K (m : ℕ) : ℤ := 8*(m:ℤ)^2+1

/-- Row and column weights. The index 3m is treated separately. -/
def weight (m i : ℕ) : ℤ :=
  if i < m then (2*(i:ℤ)+1)^2 - K m
  else if 3*m < i then (2*(i:ℤ)-6*m)^2 - K m
  else if i = 3*m then 0
  else K m - 2*((i:ℤ)-3*m)^2

def fee (m s : ℕ) : ℤ :=
  if 2*m ≤ s ∧ s < 3*m then (2*(s:ℤ)-6*m+1)^2
  else if 5*m ≤ s ∧ s ≤ 6*m then (2*(s:ℤ)-12*m)^2
  else 2*K m + 1

def slack (m i j : ℕ) := weight m i + weight m j + fee m (i+j)

variable {m i j : ℕ}

theorem K_pos (m : ℕ) : 0 < K m := by
  unfold K
  nlinarith [sq_nonneg (m:ℤ)]

theorem mid (hi : m ≤ i) (hi' : i < 3*m) :
    weight m i = K m - 2*((i:ℤ)-3*m)^2 := by
  simp [weight,show ¬i < m by omega,show ¬3*m < i by omega,hi'.ne]

theorem mid_pos (hi : m ≤ i) (hi' : i < 3*m) : 0 < weight m i := by
  rw [mid hi hi',K]
  have a : 0 ≤ (i:ℤ)-m := by omega
  have b : 0 ≤ 5*(m:ℤ)-i := by omega
  nlinarith [mul_nonneg a b]

theorem bound (m i : ℕ) : -K m ≤ weight m i := by
  by_cases h : i < m
  · rw [weight,if_pos h]
    linarith [sq_nonneg (2*(i:ℤ)+1)]
  by_cases t : 3*m < i
  · rw [weight,if_neg h,if_pos t]
    linarith [sq_nonneg (2*(i:ℤ)-6*m)]
  by_cases e : i = 3*m
  · rw [weight,if_neg h,if_neg t,if_pos e]
    linarith [K_pos m]
  linarith [mid_pos (le_of_not_gt h) (show i < 3*m by omega),K_pos m]

theorem fee_nonneg (m s : ℕ) : 0 ≤ fee m s := by
  unfold fee
  split_ifs
  · exact sq_nonneg _
  · exact sq_nonneg _
  · linarith [K_pos m]

theorem low_slack (hi : i < m) (hj : m ≤ j) (hj' : j < 3*m)
    (hs : 2*m ≤ i+j ∧ i+j < 3*m) :
    slack m i j = 2*(2*(i:ℤ)+j+1-3*m)^2 := by
  rw [slack,mid hj hj',weight,if_pos hi,fee,if_pos hs,Nat.cast_add]
  ring

theorem high_slack (hi : m ≤ i) (hi' : i < 3*m) (hj : 3*m < j)
    (hs : 5*m ≤ i+j ∧ i+j ≤ 6*m) :
    slack m i j = 2*(2*(j:ℤ)+i-9*m)^2 := by
  rw [slack,mid hi hi',weight,if_neg (by omega : ¬j < m),if_pos hj,fee,
    if_neg (by omega : ¬(2*m ≤ i+j ∧ i+j < 3*m)),if_pos hs,Nat.cast_add]
  ring

theorem away (h₁ : ¬(2*m ≤ i+j ∧ i+j < 3*m))
    (h₂ : ¬(5*m ≤ i+j ∧ i+j ≤ 6*m)) : 0 < slack m i j := by
  rw [slack,fee,if_neg h₁,if_neg h₂]
  linarith [bound m i,bound m j]

theorem inner_bound (hi : m ≤ i) (hi' : i ≤ 3*m) : 0 ≤ weight m i := by
  rcases lt_or_eq_of_le hi' with a|a
  · exact (mid_pos hi a).le
  · simp [weight,a,show ¬3*m < m by omega]

theorem inner_positive (hi : m ≤ i) (hi' : i < 3*m) (hij : i ≤ j) (hj : j ≤ 3*m) :
    0 < slack m i j := by
  unfold slack
  linarith [mid_pos hi hi',inner_bound (hi.trans hij) hj,fee_nonneg m (i+j)]

theorem center_zero (m : ℕ) : slack m (3*m) (3*m) = 0 := by
  have h : weight m (3*m) = 0 := by simp [weight,show ¬3*m < m by omega]
  rw [slack,h,fee,if_neg (by omega),if_pos (by omega)]
  push_cast
  ring

theorem ordered_slack (hij : i ≤ j) (hj : j ≤ 4*m) :
    0 ≤ slack m i j ∧ (slack m i j = 0 ↔ linked m i j) := by
  have reduce (u : 0 < slack m i j) (v : ¬linked m i j) :
      0 ≤ slack m i j ∧ (slack m i j = 0 ↔ linked m i j) := by
    simp [u.le,u.ne',v]
  by_cases l : 2*m ≤ i+j ∧ i+j < 3*m
  · by_cases low : i < m
    · rw [low_slack low (by omega) (by omega) l]
      refine ⟨mul_nonneg (by decide) (sq_nonneg _), ?_⟩
      rw [mul_eq_zero,sq_eq_zero_iff]
      unfold linked arm
      omega
    · exact reduce (inner_positive (by omega) (by omega) hij (by omega))
        (by unfold linked arm; omega)
  by_cases h : 5*m ≤ i+j ∧ i+j ≤ 6*m
  · by_cases high : 3*m < j
    · rw [high_slack (by omega) (by omega) high h]
      refine ⟨mul_nonneg (by decide) (sq_nonneg _), ?_⟩
      rw [mul_eq_zero,sq_eq_zero_iff]
      unfold linked arm
      omega
    by_cases same : i = 3*m
    · have v : j = 3*m := by omega
      rw [same,v,center_zero]
      exact ⟨le_rfl,iff_of_true rfl (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
    exact reduce (inner_positive (by omega) (by omega) hij (by omega))
      (by unfold linked arm; omega)
  exact reduce (away l h) (by unfold linked arm; omega)

theorem certificate (m : ℕ) : exposes (perm m) (weight m) (fee m) := by
  intro i j
  rw [perm_iff]
  change 0 ≤ slack m i.val j.val ∧ (slack m i.val j.val = 0 ↔ _)
  rcases le_total i.val j.val with h|h
  · exact ordered_slack h (by omega)
  · have eq : slack m i.val j.val = slack m j.val i.val := by
      rw [slack,slack,add_comm (weight m i.val),add_comm i.val]
    rw [eq,link_comm]
    exact ordered_slack h (by omega)

theorem unique (m : ℕ) : degeneracy (perm m) = 1 := unique_of_exposes (certificate m)

end MathResearch.XRay
