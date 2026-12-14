import MathResearch.Rigid.Three

/-!
# Arredondo's Conjecture 2 (2014 thesis, p. 43)

When the range [m,m+1] occurs at order n, a graph on that same
number of vertices should realize each of m and m+1 in half the
rotations. This holds for m positive. The case m=0 fails at every
order at least three.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {n m : ℕ} {D : Disk (Fin n)}

def Consecutive (D : Disk (Fin n)) (m : ℕ) : Prop :=
  ∀ g, (∃ s, Gives D s g) ↔ g = m ∨ g = m+1

def EqualSpectrum (D : Disk (Fin n)) (m : ℕ) : Prop :=
  Consecutive D m ∧ Balanced D m

def Conjecture2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ), (∃ D : Disk (Fin n), Consecutive D m) →
    ∃ E : Disk (Fin n), EqualSpectrum E m

theorem Matched.range {τ : Mask (Fin n) → Mask (Fin n)} (h : Matched D m τ) :
    Consecutive D m := by
  intro g
  constructor
  · rintro ⟨s,e⟩
    rcases h.pair s with p | p
    · exact Or.inl (unique_genus e p.1)
    · exact Or.inr (unique_genus e p.1)
  · let s : Mask (Fin n) := fun _ => false
    rintro (rfl | rfl)
    · rcases h.pair s with p | p
      · exact ⟨_,p.1⟩
      · exact ⟨_,p.2⟩
    · rcases h.pair s with p | p
      · exact ⟨_,p.2⟩
      · exact ⟨_,p.1⟩

/-- Necessary and sufficient conditions at the specified order. -/
theorem equal_spectrum_iff (hn : 0 < n) (m : ℕ) :
    (∃ D : Disk (Fin n), EqualSpectrum D m) ↔ 0 < m ∧ 2*m+1 ≤ n := by
  constructor
  · rintro ⟨D,_,f⟩
    exact (classification hn m).mp ⟨D,f⟩
  · rintro ⟨a,b⟩
    obtain ⟨W,τ,h⟩ := all_sizes a b
    exact ⟨W,h.range,h.balanced (by simpa using hn)⟩

/-- The full implication for a positive lower genus. -/
theorem positive (hm : 0 < m) (w : Consecutive D m) :
    ∃ E : Disk (Fin n), EqualSpectrum E m := by
  obtain ⟨s,e⟩ := (w _).mpr (Or.inr rfl)
  have := boundaries_pos D s
  simp only [Gives,Fintype.card_fin] at e
  exact (equal_spectrum_iff (by omega) m).mpr ⟨hm,by omega⟩

theorem three_range : Consecutive Three.word 0 := by
  intro g
  constructor
  · rintro ⟨s,e⟩
    simp only [Gives,Three.boundary,Three.wanted,Fintype.card_fin] at e
    split at e <;> omega
  · rintro (rfl | rfl)
    · refine ⟨fun i => decide (i = 1),?_⟩
      rw [Gives,Three.boundary,Fintype.card_fin]
      decide +kernel
    · refine ⟨fun _ => false,?_⟩
      rw [Gives,Three.boundary,Fintype.card_fin]
      decide +kernel

theorem Consecutive.pad (w : Consecutive D m) : Consecutive (Rigid.pad D) m := by
  intro g
  rw [← w g]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨rest s,(gives_pad _ _ _).mp h⟩
  · rintro ⟨s,h⟩
    let t : Mask (Fin (n+1)) := Fin.cons (α := fun _ => Bool) false s
    have e : rest t = s := by funext i; simp [t,rest]
    exact ⟨t,(gives_pad _ _ _).mpr (e.symm ▸ h)⟩

/-- For every n ≥ 3 the premise holds with m=0 and no possible
replacement graph at that order has equal frequencies. -/
theorem zero_case (hn : 3 ≤ n) :
    (∃ D : Disk (Fin n), Consecutive D 0) ∧ ¬ ∃ E : Disk (Fin n), EqualSpectrum E 0 := by
  constructor
  · induction n,hn using Nat.le_induction with
    | base => exact ⟨_,three_range⟩
    | succ n _ ih =>
      obtain ⟨D,h⟩ := ih
      exact ⟨_,h.pad⟩
  · rw [equal_spectrum_iff (by omega)]
    simp

theorem refutation : ¬ Conjecture2 := by
  intro h
  exact (zero_case (n := 3) le_rfl).2 (h 3 (by decide) 0 ⟨_,three_range⟩)

end MathResearch.Rigid
