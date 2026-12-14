import MathResearch.Chord.Binary

/-!
# A disk with orientable bands

A label has two feet on the boundary, with distinct positions in a finite
sequence of slots. Unoccupied slots are permitted. No ordering of the two feet of
one band is required. For two different labels the binary entry is the
parity of the feet of the second between the two feet of the first.
-/

namespace MathResearch.Chord

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Disk (ι : Type) [Fintype ι] where
  slots : ℕ
  pos : ι → Bool → ℕ
  bounds : ∀ i a, pos i a < slots
  distinct : ∀ i a j b, pos i a = pos j b → i = j ∧ a = b

def before (a k : ℕ) : Bit := if a < k then 1 else 0

def link (a b c d : ℕ) : Bit := (before c a + before d a) + (before c b + before d b)

theorem before_pair {a b : ℕ} (h : a ≠ b) : before a b + before b a = 1 := by
  rcases lt_or_gt_of_ne h with l | l
  · simp [before, l, not_lt_of_ge l.le]
  · simp [before, l, not_lt_of_ge l.le]

theorem link_self {a b : ℕ} (h : a ≠ b) : link a b a b = 1 := by
  simpa [link, show before a a = 0 by simp [before], show before b b = 0 by simp [before]]
    using before_pair h.symm

theorem link_flip (a b c d : ℕ) : link b a c d = link a b c d := by
  unfold link
  rw [add_comm]

theorem link_flip_right (a b c d : ℕ) : link a b d c = link a b c d := by
  unfold link
  rw [add_comm (before d a), add_comm (before d b)]

theorem link_swap {a b c d : ℕ} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    link a b c d = link c d a b := by
  suffices link a b c d + link c d a b = 0 by
    rw [← add_zero (link a b c d), ← this, twice_left]
  calc
    _ = (before a c + before c a) + (before a d + before d a) +
        ((before b c + before c b) + (before b d + before d b)) := by unfold link; ac_rfl
    _ = 0 := by rw [before_pair ac, before_pair ad, before_pair bc, before_pair bd]; simp

namespace Disk

variable (D : Disk ι)

abbrev L (i : ι) := D.pos i false
abbrev R (i : ι) := D.pos i true

def matrix (i j : ι) : Bit :=
  if i = j then 0 else link (D.L i) (D.R i) (D.L j) (D.R j)

omit [DecidableEq ι] in
theorem different {i j : ι} (h : i ≠ j) (a b : Bool) : D.pos i a ≠ D.pos j b :=
  fun e => h (D.distinct i a j b e).1

omit [DecidableEq ι] in
theorem ends (i : ι) : D.L i ≠ D.R i :=
  fun e => Bool.false_ne_true (D.distinct i false i true e).2

@[simp] theorem diagonal (i : ι) : D.matrix i i = 0 := by simp [matrix]

theorem symmetric (i j : ι) : D.matrix i j = D.matrix j i := by
  by_cases e : i = j
  · subst j; rfl
  · rw [matrix, matrix, if_neg e, if_neg (Ne.symm e)]
    exact link_swap (D.different e _ _) (D.different e _ _) (D.different e _ _) (D.different e _ _)

theorem off_diagonal {i j : ι} (e : i ≠ j) :
    D.matrix i j = link (D.L i) (D.R i) (D.L j) (D.R j) := if_neg e

theorem parity (i j : ι) :
    link (D.L i) (D.R i) (D.L j) (D.R j) = D.matrix i j + if j = i then 1 else 0 := by
  by_cases e : i = j
  · subst j
    simp [link_self (D.ends i)]
  · simp [D.off_diagonal e, Ne.symm e]

end Disk

end MathResearch.Chord
