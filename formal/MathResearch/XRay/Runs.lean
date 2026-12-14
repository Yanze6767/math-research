import MathResearch.XRay.Family

/-!
# Exact X-rays of the involutions
-/

namespace MathResearch.XRay

open Finset

variable {m : ℕ}

theorem line_iff {s : ℕ} (i : Board m) :
    i ∈ line (perm m) s ↔ i.val + (perm m i).val = s := by simp [line]

theorem low {k : ℕ} (h : k < m) : xray (perm m) (2*m+k) = 2 := by
  rw [xray,card_eq_two]
  refine ⟨⟨m-1-k,by omega⟩,⟨m+1+2*k,by omega⟩,by simp only [ne_eq,Fin.ext_iff];omega,?_⟩
  ext i
  have e := mate_linked i.isLt
  unfold linked arm at e
  simp only [line_iff,mem_insert,mem_singleton,Fin.ext_iff,perm_val]
  omega

theorem high {k : ℕ} (h : k < m) : xray (perm m) (5*m+k) = 2 := by
  rw [xray,card_eq_two]
  refine ⟨⟨4*m-k,by omega⟩,⟨m+2*k,by omega⟩,by simp only [ne_eq,Fin.ext_iff];omega,?_⟩
  ext i
  have e := mate_linked i.isLt
  unfold linked arm at e
  simp only [line_iff,mem_insert,mem_singleton,Fin.ext_iff,perm_val]
  omega

theorem center (m : ℕ) : xray (perm m) (6*m) = 1 := by
  rw [xray,card_eq_one]
  refine ⟨⟨3*m,by omega⟩,?_⟩
  ext i
  have e := mate_linked i.isLt
  unfold linked arm at e
  simp only [line_iff,mem_singleton,Fin.ext_iff,perm_val]
  omega

theorem support_iff (m s : ℕ) :
    0 < xray (perm m) s ↔ (2*m ≤ s ∧ s < 3*m) ∨ (5*m ≤ s ∧ s ≤ 6*m) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (xray_pos _ _).mp h
    have e := mate_linked i.isLt
    unfold linked arm at e
    rw [perm_val] at hi
    omega
  · intro e
    rcases e with e | e
    · rw [← Nat.add_sub_of_le e.1,low (by omega)]
      omega
    · by_cases a : s = 6*m
      · rw [a,center]
        exact Nat.one_pos
      rw [← Nat.add_sub_of_le e.1,high (by omega)]
      omega

theorem long_run (m : ℕ) : run (perm m) (5*m) (m+1) := by
  intro k hk
  rw [support_iff]
  omega

end MathResearch.XRay
