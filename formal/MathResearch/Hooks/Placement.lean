import MathResearch.Hooks.Swing
import MathResearch.Hooks.Relay

/-!
# Realizing displacements as pairs of positions at the required distances
-/

namespace MathResearch.Hooks

open Near

def sites (x y z : ℤ) (L R : ℤ → Prop) : Set ℤ :=
  {p | (∃ i, L i ∧ x-z*i = p) ∨ (∃ j, R j ∧ y+z*j = p)}

def distances (x y z : ℤ) (I : ℤ → Prop) : Set ℤ :=
  {d | ∃ i, I i ∧ y-x+2*z*i = d}

theorem Shift.pack {I L R : ℤ → Prop} (a : Shift I L R)
    {x y z : ℤ} (hz : z ≠ 0) (sep : ∀ i, L i → ∀ j, R j → x-z*i ≠ y+z*j) :
    Pack (sites x y z L R) (distances x y z I) := by
  obtain ⟨f,m,l,r⟩ := a
  apply fromPairs I (fun i => x - z*(i + f i)) (fun i => y + z*(i - f i))
  · intro i hi
    exact ⟨Or.inl ⟨_,(m i hi).1,rfl⟩,Or.inr ⟨_,(m i hi).2,rfl⟩⟩
  · intro i hi j hj e
    exact l _ hi _ hj (mul_left_cancel₀ hz (sub_right_injective e))
  · intro i hi j hj e
    exact r _ hi _ hj (mul_left_cancel₀ hz (add_left_cancel e))
  · intro i hi j hj
    exact sep _ (m i hi).1 _ (m j hj).2
  · rintro d ⟨i,hi,rfl⟩
    exact ⟨i,hi,by ring⟩

/-- In local coordinates the two arms are x-z*i and y+z*i. Rank h is
left empty. The new pair of length z uses ranks b-1 and b on the other arm. -/
theorem swing_pack {x y z M h b : ℤ} (hz : 0 < z)
    (sep : ∀ i, 1 ≤ i → i ≤ M+1 → ∀ j, -1 ≤ j → j ≤ M → x-z*i ≠ y+z*j)
    (hp : 1 ≤ h) (hb : 0 ≤ b) (count : M = h+2*b-1) (ne : h ≠ 3 ∨ b ≠ 1) :
    Pack (sites x y z (fun i => 1 ≤ i ∧ i ≤ M+1 ∧ i ≠ h) (fun j => -1 ≤ j ∧ j ≤ M))
      (insert z (distances x y z (fun i => 1 ≤ i ∧ i ≤ M))) := by
  have a := (Swing.criterion hp hb count).2 ne
  unfold Swing at a
  have p := a.pack (x:=x) (y:=y) hz.ne'
    (fun i hi j hj => sep i hi.1 hi.2.1 j hj.1 hj.2.1)
  have q : Pack {y+z*(b-1),y+z*b} {z} := by
    simpa only [show y+z*b-(y+z*(b-1)) = z by ring] using
      Pack.single (y+z*(b-1)) (y+z*b)
  have both := q.join p (by
    rintro i (rfl|e)
    · rintro (⟨u,hu,eq⟩|⟨v,hv,eq⟩)
      · exact sep u hu.1 hu.2.1 _ (by omega) (by omega) eq
      · exact hv.2.2.1 (mul_left_cancel₀ hz.ne' (add_left_cancel eq))
    · change i = y+z*b at e
      subst i
      rintro (⟨u,hu,eq⟩|⟨v,hv,eq⟩)
      · exact sep u hu.1 hu.2.1 _ (by omega) (by omega) eq
      · exact hv.2.2.2 (mul_left_cancel₀ hz.ne' (add_left_cancel eq)))
  apply both.mono
  · rintro i ((rfl|e)|(a|⟨j,hj,rfl⟩))
    · exact Or.inr ⟨b-1,by omega,rfl⟩
    · exact Or.inr ⟨b,by omega,(show i = _ from e).symm⟩
    · exact Or.inl a
    · exact Or.inr ⟨j,⟨hj.1,hj.2.1⟩,rfl⟩
  · rintro i (rfl|t)
    · exact Or.inl rfl
    · exact Or.inr t

/-- Use negative stride to put rank zero at the outside of each arm. -/
theorem relay_pack {x y X Y : ℤ} (lt : x < y) (gap : (y-x)%4 = 0)
    (sep : ∀ i, Changed x y i → ∀ j, Relay x y j → X+i ≠ Y-j) :
    Pack (sites X Y (-1) (Changed x y) (Relay x y))
      (distances X Y (-1) (Relay x y)) := by
  apply (relay lt gap).pack (by decide)
  simpa only [neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg] using sep

end MathResearch.Hooks
