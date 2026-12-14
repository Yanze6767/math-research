import MathResearch.Chord.Examples

/-!
# The finite slot checks

A triangle in increasing order of left endpoints has increasing
positions a,b,c,d,e,f and pairs ad, be, cf. Check all choices of
the other two positions p,q among the eight slots. A second, smaller
check treats two arbitrary chords in four slots.
-/

namespace MathResearch.Chord.Diagram

def FitsFour (a b c d e f p q : ℕ) : Prop :=
  ∃ (s : Fin 8) (j : Fin 4), ∀ i : Fin 4,
    let l := rot 4 s ((exampleFour j).l i)
    let r := rot 4 s ((exampleFour j).r i)
    SamePair l r a d ∨ SamePair l r b e ∨ SamePair l r c f ∨ SamePair l r p q

instance (a b c d e f p q : ℕ) : Decidable (FitsFour a b c d e f p q) := by
  unfold FitsFour
  infer_instance

def Fresh (p a b c d e f : ℕ) : Prop :=
  p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d ∧ p ≠ e ∧ p ≠ f

instance (p a b c d e f : ℕ) : Decidable (Fresh p a b c d e f) := by
  unfold Fresh
  infer_instance

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 1024 in
theorem check_four :
    ∀ a b : Fin 8, a < b → ∀ c : Fin 8, b < c → ∀ d : Fin 8, c < d →
    ∀ e : Fin 8, d < e → ∀ f : Fin 8, e < f →
    ∀ p : Fin 8, Fresh p a b c d e f → ∀ q : Fin 8, p < q → Fresh q a b c d e f →
      FitsFour a b c d e f p q := by
  decide +kernel

def FitsTwo (a b c d : ℕ) : Prop :=
  ∃ (s : Fin 4) (j : Bool), ∀ i : Fin 2,
    let l := rot 2 s ((exampleTwo j).l i)
    let r := rot 2 s ((exampleTwo j).r i)
    SamePair l r a b ∨ SamePair l r c d

instance (a b c d : ℕ) : Decidable (FitsTwo a b c d) := by
  unfold FitsTwo
  infer_instance

theorem check_two :
    ∀ a b c d : Fin 4, a < b → c < d → a ≠ c → b ≠ d → a ≠ d → c ≠ b → FitsTwo a b c d := by
  decide +kernel

end MathResearch.Chord.Diagram
