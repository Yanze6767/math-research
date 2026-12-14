import MathResearch.Hooks.Steps

/-!
# A prescribed missing rank on one arm and two adjacent free ranks on the other
-/

namespace MathResearch.Hooks.Swing

/-- Three short lists avoid recursing into the unique obstruction. -/
private def delta (s : List ℤ) (i : ℤ) : ℤ := (s[i.toNat-1]?).getD 0

private theorem byList {M : ℕ} {h b : ℤ} (s : List ℤ)
    (ok : ∀ i : Fin M,
      let t : ℤ := (i.val : ℤ) + 1
      let l := t + delta s t
      let r := t - delta s t
      (1 ≤ l ∧ l ≤ (M : ℤ)+1 ∧ l ≠ h) ∧
      (-1 ≤ r ∧ r ≤ (M : ℤ) ∧ r ≠ b-1 ∧ r ≠ b) ∧
      ∀ j : Fin M, let u : ℤ := (j.val : ℤ) + 1
        (l = u + delta s u ∨ r = u - delta s u) → t = u) :
    Swing M h b := by
  have choose (i : ℤ) (hi : 1 ≤ i ∧ i ≤ (M : ℤ)) :
      ∃ j : Fin M, i = (j.val : ℤ)+1 := by
    refine ⟨⟨(i-1).toNat,by omega⟩,?_⟩
    simp only
    omega
  refine ⟨delta s,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := choose i hi
    exact ⟨(ok j).1,(ok j).2.1⟩
  · intro i hi j hj e
    obtain ⟨a,rfl⟩ := choose i hi
    obtain ⟨b,rfl⟩ := choose j hj
    exact (ok a).2.2 b (Or.inl e)
  · intro i hi j hj e
    obtain ⟨a,rfl⟩ := choose i hi
    obtain ⟨b,rfl⟩ := choose j hj
    exact (ok a).2.2 b (Or.inr e)

private theorem leaf₁ : Swing 10 3 4 :=
  byList (M:=10) [0,0,4,4,-1,-1,-1,3,0,0] (by decide)

private theorem leaf₂ : Swing 9 4 3 :=
  byList (M:=9) [1,1,-2,5,1,-1,1,-1,1] (by decide)

private theorem leaf₃ : Swing 7 6 1 :=
  byList (M:=7) [2,0,-2,0,2,-1,1] (by decide)

private theorem go (N : ℕ) (h b : ℤ) (hp : 1 ≤ h) (hb : 0 ≤ b)
    (count : h + 2*b - 1 = (N : ℤ)) (exc : h ≠ 3 ∨ b ≠ 1) :
    Swing N h b := by
  induction N using Nat.strong_induction_on generalizing h b with
  | h N ih =>
    by_cases z : b = 0
    · rw [← count,z,show h + 2*0 - 1 = h-1 by omega]
      exact zero h
    by_cases z₁ : h = 3 ∧ b = 4
    · obtain ⟨rfl,rfl⟩ := z₁
      rw [show (N : ℤ) = 10 by omega]
      exact leaf₁
    by_cases z₂ : h = 4 ∧ b = 3
    · obtain ⟨rfl,rfl⟩ := z₂
      rw [show (N : ℤ) = 9 by omega]
      exact leaf₂
    by_cases z₃ : h = 6 ∧ b = 1
    · obtain ⟨rfl,rfl⟩ := z₃
      rw [show (N : ℤ) = 7 by omega]
      exact leaf₃
    have lower (L x y : ℤ) (sm : L < (N : ℤ)) (pos : 1 ≤ x) (nn : 0 ≤ y)
        (eq : L = x+2*y-1) (ne : x ≠ 3 ∨ y ≠ 1) : Swing L x y := by
      have e : (L.toNat : ℤ) = L := by omega
      have v := ih L.toNat (by omega) x y pos nn (by omega) ne
      rwa [e] at v
    by_cases far : b+2 < h
    · apply attach (by omega) far count.symm
      apply lower <;> omega
    let t := h/2
    let A := b+t
    by_cases odd_h : h%2 = 1
    · rw [show (N : ℤ) = 2*A by dsimp [A,t]; omega]
      apply even (t:=t) (by omega) (by dsimp [t]; omega)
        (by dsimp [A,t]; omega) (by dsimp [t]; omega) rfl
      apply lower <;> dsimp [A,t] <;> omega
    · rw [show (N : ℤ) = 2*A-1 by dsimp [A,t]; omega]
      apply odd (t:=t) (by omega) (by dsimp [t]; omega)
        (by dsimp [A,t]; omega) (by dsimp [t]; omega) rfl
      apply lower <;> dsimp [A,t] <;> omega

theorem criterion {M h b : ℤ} (hp : 1 ≤ h) (hb : 0 ≤ b) (count : M = h+2*b-1) :
    Swing M h b ↔ h ≠ 3 ∨ b ≠ 1 := by
  constructor
  · rintro ⟨f,m,_⟩
    by_contra bad
    have a := m 1 (by constructor <;> omega)
    omega
  · intro exc
    have v := go M.toNat h b hp hb (by omega) exc
    rwa [show (M.toNat : ℤ) = M by omega] at v

end MathResearch.Hooks.Swing
