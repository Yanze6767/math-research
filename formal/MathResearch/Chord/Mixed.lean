import MathResearch.Chord.Annulus
import MathResearch.Chord.One

/-!
# The mixed genus-one attachment

Choose the positive arc between the feet of each chord that contains
no complete chord. If the ordinary interval contains a chord, take its
complement. In the absence of a separated triple this can always be
done. The switch bit records which chosen arcs wrap across the cut.
-/

namespace MathResearch.Chord

variable {n : ℕ}

/-- In the folded order the outer feet run in reverse. -/
theorem mixed_link {a b c d : ℕ} (ha : a < 2*n) (hb : b < 2*n)
    (hc : c < 2*n) (hd : d < 2*n) :
    link (foldPos n false a) (foldPos n true b)
      (foldPos n false c) (foldPos n true d) =
    before c a + (1 + before b d) := by
  have low : ¬4*n+1-d < a+1 := by omega
  have high : c+1 < 4*n+1-b := by omega
  have reverse : 4*n+1-d < 4*n+1-b ↔ b < d := by omega
  simp [link, foldPos, before, low, high, reverse]

namespace Diagram

variable (w : Diagram n)

def Outside (i j : Fin n) : Prop :=
  w.r j < w.l i ∨ w.r i < w.l j ∨ w.Contains j i

def Separated : Prop := ∃ i j k, w.Contains i j ∧ w.Outside i k

def Wrap (i : Fin n) := ∃ j, w.Contains i j

instance (i : Fin n) : Decidable (w.Wrap i) := by unfold Wrap; infer_instance

def mixed : Choice n := fun i a => if w.Wrap i then !a else a

/-- The cut band has coordinates (0,1). Every ordinary band has
coordinates (1, switch bit). -/
def first : Option (Fin n) → Bit
  | none => 0
  | some _ => 1

def second : Option (Fin n) → Bit
  | none => 1
  | some i => if w.Wrap i then 1 else 0

theorem mixed_base (i : Fin n) : w.mat w.mixed none (some i) = 1 := by
  rw [w.base]; by_cases h : w.Wrap i <;> simp [mixed, h]

/-- The absence of complete chords in the chosen arcs excludes precisely
the endpoint inversions which would spoil the rank-two representation. -/
theorem mixed_entry (no : ¬ w.Separated) {i j : Fin n} (ne : i ≠ j) :
    w.mat w.mixed (some i) (some j) = w.second (some j) + w.second (some i) := by
  have li := w.pos_lt i false
  have lj := w.pos_lt j false
  change w.l i < 2*n at li
  change w.l j < 2*n at lj
  have ri := w.bounded i
  have rj := w.bounded j
  have oi := w.ordered i
  have oj := w.ordered j
  have ll := mt (w.left_unique i j) ne
  have rr := mt (w.right_unique i j) ne
  have lr := w.separate i j
  have rl := w.separate j i
  have side (x y : Fin n) (h : w.Wrap x) : ¬w.Outside x y := by
    obtain ⟨k, hk⟩ := h
    exact fun out => no ⟨x,k,y,hk,out⟩
  rw [w.entry w.mixed ne]
  by_cases hi : w.Wrap i
  · have ai := side i j hi
    unfold Outside Nesting.Word.Contains at ai
    by_cases hj : w.Wrap j
    · have aj := side j i hj
      unfold Outside Nesting.Word.Contains at aj
      simp only [mixed, second, if_pos hi, if_pos hj, Bool.not_false, Bool.not_true]
      rw [link_flip, link_flip_right, mixed_link ri li rj lj]
      unfold before
      split_ifs <;> first | omega | simp
    · have aj : ¬w.Contains j i := fun c => hj ⟨i,c⟩
      unfold Nesting.Word.Contains at aj
      simp only [mixed, second, if_pos hi, if_neg hj, Bool.not_false, Bool.not_true]
      rw [link_flip, mixed_link ri li lj rj]
      unfold before
      split_ifs <;> first | omega | simp
  · have ai : ¬w.Contains i j := fun c => hi ⟨j,c⟩
    unfold Nesting.Word.Contains at ai
    by_cases hj : w.Wrap j
    · have aj := side j i hj
      unfold Outside Nesting.Word.Contains at aj
      simp only [mixed, second, if_neg hi, if_pos hj, Bool.not_false, Bool.not_true]
      rw [link_flip_right, mixed_link li ri rj lj]
      unfold before
      split_ifs <;> first | omega | simp
    · have aj : ¬w.Contains j i := fun c => hj ⟨i,c⟩
      unfold Nesting.Word.Contains at aj
      simp only [mixed, second, if_neg hi, if_neg hj]
      rw [mixed_link li ri lj rj]
      unfold before
      split_ifs <;> first | omega | simp

theorem mixed_shape (no : ¬w.Separated) (i j : Option (Fin n)) :
    w.mat w.mixed i j = first i * w.second j + w.second i * first j := by
  cases i with
  | none =>
    cases j with
    | none => simp [first]
    | some j => simp [w.mixed_base, first, second]
  | some i =>
    cases j with
    | none => rw [w.symmetry]; simp [w.mixed_base, first, second]
    | some j =>
      by_cases e : i = j
      · subst j; simp [first]
      · simpa only [first, one_mul, mul_one] using w.mixed_entry no e

theorem mixed_genus (hn : 0 < n) (no : ¬w.Separated) : w.genus w.mixed = 1 := by
  let i : Fin n := ⟨0,hn⟩
  rw [w.genus_eq]
  apply exactly_one
  apply le_antisymm (pair_upper first w.second (w.mixed_shape no))
  exact pair_lower (w.diag _ none) (w.diag _ (some i)) (w.mixed_base i)
    ((w.symmetry _ _ _).trans (w.mixed_base i))

end Diagram

end MathResearch.Chord
