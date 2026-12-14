import MathResearch.Near.Pack
import Mathlib.Tactic.Ring

/-!
# Distance-preserving displacements on the two sides of a strip
-/

namespace MathResearch.Hooks

/-- For indices i in I the two new ranks are i + f i and i - f i.
Each arm is used injectively, and the sum of the ranks is unchanged. -/
def Shift (I L R : ℤ → Prop) : Prop :=
  ∃ f : ℤ → ℤ,
    (∀ i, I i → L (i + f i) ∧ R (i - f i)) ∧
    (∀ i, I i → ∀ j, I j → i + f i = j + f j → i = j) ∧
    (∀ i, I i → ∀ j, I j → i - f i = j - f j → i = j)

namespace Shift
variable {I L R I' L' R' : ℤ → Prop}

theorem constant (k : ℤ) (h : ∀ i, I i → L (i+k) ∧ R (i-k)) : Shift I L R :=
  ⟨fun _ => k,h,fun _ _ _ _ e => by dsimp only at e; omega,fun _ _ _ _ e => by dsimp only at e; omega⟩

theorem narrow (u : Shift I L R) (a : ∀ i, I' i → I i)
    (b : ∀ i, L i → L' i) (c : ∀ i, R i → R' i) : Shift I' L' R' := by
  obtain ⟨f,m,l,r⟩ := u
  exact ⟨f,fun i h => ⟨b _ (m i (a i h)).1,c _ (m i (a i h)).2⟩,
    fun i h j k => l i (a i h) j (a j k),fun i h j k => r i (a i h) j (a j k)⟩

theorem glue (u : Shift I L R) (v : Shift I' L' R')
    (ls : ∀ i, L i → L' i → False) (rs : ∀ i, R i → R' i → False) :
    Shift (fun i => I i ∨ I' i) (fun i => L i ∨ L' i) (fun i => R i ∨ R' i) := by
  classical
  obtain ⟨f,m,l,r⟩ := u
  obtain ⟨g,n,a,b⟩ := v
  refine ⟨fun i => if I i then f i else g i,?_,?_,?_⟩
  · intro i hi
    by_cases h : I i
    · simp only [if_pos h]
      exact ⟨Or.inl (m i h).1,Or.inl (m i h).2⟩
    · simp only [if_neg h]
      exact ⟨Or.inr (n i (hi.resolve_left h)).1,Or.inr (n i (hi.resolve_left h)).2⟩
  · intro i hi j hj
    dsimp only
    split_ifs with e d d <;> intro eq
    · exact l i e j d eq
    · exact (ls _ (m i e).1 (eq.symm ▸ (n j (hj.resolve_left d)).1)).elim
    · exact (ls _ (m j d).1 (eq ▸ (n i (hi.resolve_left e)).1)).elim
    · exact a i (hi.resolve_left e) j (hj.resolve_left d) eq
  · intro i hi j hj
    dsimp only
    split_ifs with e d d <;> intro eq
    · exact r i e j d eq
    · exact (rs _ (m i e).2 (eq.symm ▸ (n j (hj.resolve_left d)).2)).elim
    · exact (rs _ (m j d).2 (eq ▸ (n i (hi.resolve_left e)).2)).elim
    · exact b i (hi.resolve_left e) j (hj.resolve_left d) eq

theorem translate (u : Shift I L R) (a : ℤ) :
    Shift (fun i => I (i-a)) (fun i => L (i-a)) (fun i => R (i-a)) := by
  obtain ⟨f,m,l,r⟩ := u
  refine ⟨fun i => f (i-a),?_,?_,?_⟩
  · intro i h
    dsimp only
    have a₁ := (m _ h).1
    have a₂ := (m _ h).2
    constructor
    · convert a₁ using 1
      omega
    · convert a₂ using 1
      omega
  · intro i hi j hj e
    dsimp only at e
    have := l _ hi _ hj (by omega)
    omega
  · intro i hi j hj e
    dsimp only at e
    have := r _ hi _ hj (by omega)
    omega

theorem reflect (u : Shift I L R) (a k : ℤ) :
    Shift (fun i => I (a-i)) (fun i => L (a+k-i)) (fun i => R (a-k-i)) := by
  obtain ⟨f,m,l,r⟩ := u
  refine ⟨fun i => k - f (a-i),?_,?_,?_⟩
  · intro i h
    dsimp only
    have a₁ := (m _ h).1
    have a₂ := (m _ h).2
    constructor
    · convert a₁ using 1
      omega
    · convert a₂ using 1
      omega
  · intro i hi j hj e
    dsimp only at e
    have := l _ hi _ hj (by omega)
    omega
  · intro i hi j hj e
    dsimp only at e
    have := r _ hi _ hj (by omega)
    omega

end Shift

end MathResearch.Hooks
