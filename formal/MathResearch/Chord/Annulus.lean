import MathResearch.Chord.Circuit
import MathResearch.Chord.Pivot
import MathResearch.Nesting

/-!
# The annulus model of Burns, Jonoska and Saito

Cut the annulus along an unmarked radial arc. A disk with an extra
untwisted band at that cut gives back the annulus. The disk reads one
side in increasing order and the other in decreasing order. The extra
band is labeled `none`, the ordinary bands `some i`.

A diagram uses a numbered representative of the cyclic endpoint order.
A choice assigns each foot independently to one boundary circle.
-/

namespace MathResearch.Chord

abbrev Diagram (n : ℕ) := Nesting.Word n
abbrev Choice (n : ℕ) := Fin n → Bool → Bool

variable {n : ℕ}

def foldPos (n : ℕ) (outer : Bool) (p : ℕ) : ℕ :=
  if outer then 4 * n + 1 - p else p + 1

theorem fold_range {p : ℕ} (hp : p < 2*n) (s : Bool) :
    0 < foldPos n s p ∧ foldPos n s p < 4 * n + 2 ∧ foldPos n s p ≠ 2*n+1 := by
  cases s <;> simp [foldPos] <;> omega

theorem fold_inj {p q : ℕ} (hp : p < 2*n) (hq : q < 2*n) {a b : Bool}
    (e : foldPos n a p = foldPos n b q) : p = q := by
  cases a <;> cases b <;> simp [foldPos] at e <;> omega

namespace Diagram

variable (w : Diagram n)

def pos (i : Fin n) (a : Bool) := if a then w.r i else w.l i

theorem pos_lt (i : Fin n) (a : Bool) : w.pos i a < 2 * n := by
  cases a
  · exact lt_trans (w.ordered i) (w.bounded i)
  · exact w.bounded i

theorem pos_unique (i j : Fin n) (a b : Bool) (e : w.pos i a = w.pos j b) :
    i = j ∧ a = b := by
  cases a <;> cases b
  · exact ⟨w.left_unique i j e, rfl⟩
  · exact False.elim (w.separate i j e)
  · exact False.elim (w.separate j i e.symm)
  · exact ⟨w.right_unique i j e, rfl⟩

/-- The two cut positions separate the two sides of the original circle. -/
def feet (s : Choice n) : Option (Fin n) → Bool → ℕ
  | none, false => 0
  | none, true => 2 * n + 1
  | some i, a => foldPos n (s i a) (w.pos i a)

/-- Each attachment is a disk with n+1 bands, including the cut band. -/
def disk (s : Choice n) : Disk (Option (Fin n)) where
  slots := 4 * n + 2
  pos := w.feet s
  bounds := by
    intro i a
    cases i with
    | none => cases a <;> simp [feet]; omega
    | some x =>
      have h := w.pos_lt x a
      simp only [feet, foldPos]
      split <;> omega
  distinct := by
    intro i a j b eq
    cases i with
    | none =>
      cases j with
      | none => cases a <;> cases b <;> simp [feet] at eq ⊢
      | some y =>
        have h := fold_range (w.pos_lt y b) (s y b)
        cases a <;> simp only [feet] at eq <;> omega
    | some x =>
      cases j with
      | none =>
        have h := fold_range (w.pos_lt x a) (s x a)
        cases b <;> simp only [feet] at eq <;> omega
      | some y =>
        have e := fold_inj (w.pos_lt x a) (w.pos_lt y b) (a := s x a) (b := s y b) eq
        obtain ⟨p, q⟩ := w.pos_unique x y a b e
        exact ⟨congrArg some p, q⟩

abbrev mat (s : Choice n) := (w.disk s).matrix

noncomputable def genus (s : Choice n) : ℕ := (w.disk s).genus

def Attains (g : ℕ) : Prop := ∃ s, w.genus s = g

/-- An exact two-element genus range, with its endpoints in increasing order. -/
def Two (p q : ℕ) : Prop := p < q ∧ ∀ g, w.Attains g ↔ g = p ∨ g = q

theorem genus_eq (s : Choice n) : w.genus s = handles (w.mat s) := (w.disk s).genus_eq

theorem symmetry (s : Choice n) (i j : Option (Fin n)) : w.mat s i j = w.mat s j i :=
  (w.disk s).symmetric i j

theorem diag (s : Choice n) (i : Option (Fin n)) : w.mat s i i = 0 :=
  (w.disk s).diagonal i

theorem base (s : Choice n) (i : Fin n) : w.mat s none (some i) =
    (if s i false = s i true then 0 else 1) := by
  rw [mat, Disk.off_diagonal _ (by simp)]
  have bound := w.bounded i
  have ord := w.ordered i
  simp only [Disk.L, Disk.R, disk, feet, pos, Bool.false_eq_true, ↓reduceIte, link, before,
    foldPos]
  cases s i false <;> cases s i true <;> simp <;> split_ifs <;> first | omega | simp

theorem entry (s : Choice n) {i j : Fin n} (ne : i ≠ j) :
    w.mat s (some i) (some j) =
      link (foldPos n (s i false) (w.l i)) (foldPos n (s i true) (w.r i))
           (foldPos n (s j false) (w.l j)) (foldPos n (s j true) (w.r j)) := by
  exact (w.disk s).off_diagonal (by simpa)

theorem away {s t : Choice n} {x : Fin n} (eq : ∀ i, i ≠ x → s i = t i) :
    Away (w.mat s) (w.mat t) (some x) := by
  have foot (i : Option (Fin n)) (ne : i ≠ some x) (a : Bool) :
      (w.disk s).pos i a = (w.disk t).pos i a := by
    cases i with
    | none => cases a <;> rfl
    | some i =>
      have h : i ≠ x := by simpa using ne
      change foldPos n (s i a) _ = foldPos n (t i a) _
      rw [eq i h]
  intro i j hi hj
  simp only [mat, Disk.matrix, Disk.L, Disk.R, foot i hi, foot j hj]

theorem step {s t : Choice n} {x : Fin n} (eq : ∀ i, i ≠ x → s i = t i) :
    w.genus t ≤ w.genus s + 1 := by
  rw [genus_eq, genus_eq]
  exact (w.away eq).step

end Diagram

end MathResearch.Chord
