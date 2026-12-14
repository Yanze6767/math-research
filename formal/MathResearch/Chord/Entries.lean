import MathResearch.Chord.Two

/-!
# Reading the binary matrix on the original circle

Earlier backbone positions move to the two extremes in the folded
order. Comparing two folded slots therefore only requires the side
of the earlier foot. We use this to evaluate pairs of bands.
-/

namespace MathResearch.Chord

variable {n : ℕ}

def bit (b : Bool) : Bit := if b then 1 else 0

theorem earlier {a b : ℕ} (h : a < b) (bound : b < 2*n) (u v : Bool) :
    before (foldPos n u a) (foldPos n v b) = 1 + bit u := by
  cases u <;> cases v <;> simp [foldPos, before, bit] <;> omega

theorem later {a b : ℕ} (h : a < b) (bound : b < 2*n) (u v : Bool) :
    before (foldPos n v b) (foldPos n u a) = bit u := by
  cases u <;> cases v <;> simp [foldPos, before, bit] <;> omega

/-- A band has bit one exactly when its feet are on different sides. -/
def mixedBit (s : Choice n) (i : Fin n) : Bit := bit (s i false) + bit (s i true)

theorem mixedBit_eq (s : Choice n) (i : Fin n) :
    mixedBit s i = if s i false = s i true then 0 else 1 := by
  unfold mixedBit
  cases s i false <;> cases s i true <;> simp [bit]

namespace Diagram

variable {w : Diagram n} {i j : Fin n}

def Apart (w : Diagram n) (i j : Fin n) : Prop :=
  w.r i < w.l j ∨ w.r j < w.l i

theorem arrangement (w : Diagram n) (ne : i ≠ j) :
    w.Apart i j ∨ w.Contains i j ∨ w.Contains j i ∨ w.Cross i j := by
  have ll := mt (w.left_unique i j) ne
  have rr := mt (w.right_unique i j) ne
  have lr := w.separate i j
  have rl := w.separate j i
  have oi := w.ordered i
  have oj := w.ordered j
  unfold Apart Nesting.Word.Contains Nesting.Word.Cross Nesting.Word.Hits
  omega

theorem cross_order (h : w.Cross i j) :
    (w.l i < w.l j ∧ w.l j < w.r i ∧ w.r i < w.r j) ∨
    (w.l j < w.l i ∧ w.l i < w.r j ∧ w.r j < w.r i) := by
  unfold Nesting.Word.Cross Nesting.Word.Hits at h
  omega

theorem cross_rev (h : w.Cross i j) : w.Cross j i := ⟨h.2, h.1⟩

theorem crossed_ne (h : w.Cross i j) : i ≠ j := w.hits_ne h.1

theorem contains_ne (h : w.Contains i j) : i ≠ j := by
  rintro rfl
  exact lt_irrefl _ h.1

theorem lBound (w : Diagram n) (i : Fin n) : w.l i < 2*n :=
  lt_trans (w.ordered _) (w.bounded _)

theorem entry_left (s : Choice n) (h : w.r i < w.l j) : w.mat s (some i) (some j) = 0 := by
  have oi := w.ordered i
  have oj := w.ordered j
  have ne : i ≠ j := by rintro rfl; omega
  rw [w.entry s ne, link, later (lt_trans oi h) (w.lBound j),
    later (lt_trans (lt_trans oi h) oj) (w.bounded j),
    later h (w.lBound j), later (lt_trans h oj) (w.bounded j)]
  simp

theorem entry_apart (s : Choice n) (h : w.Apart i j) : w.mat s (some i) (some j) = 0 := by
  rcases h with a | a
  · exact entry_left s a
  · exact (w.symmetry s _ _).trans (entry_left s a)

theorem entry_nested (s : Choice n) (h : w.Contains i j) :
    w.mat s (some i) (some j) = mixedBit s j := by
  have oj := w.ordered j
  rw [w.entry s (contains_ne h), link, later h.1 (w.lBound j),
    later (lt_trans h.1 oj) (w.bounded j), earlier (lt_trans oj h.2) (w.bounded i),
    earlier h.2 (w.bounded i), twice, zero_add, add_add_add_comm, twice, zero_add]
  rfl

theorem entry_cross (s : Choice n) (h : w.l i < w.l j ∧ w.l j < w.r i ∧ w.r i < w.r j) :
    w.mat s (some i) (some j) = (1 + bit (s j false)) + bit (s i true) := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h.1
  rw [w.entry s ne, link, later h.1 (w.lBound j),
    later (lt_trans h.1 (w.ordered j)) (w.bounded j),
    earlier h.2.1 (w.bounded i), later h.2.2 (w.bounded j), twice, zero_add]

theorem entry_pure {s : Choice n} (h : w.Cross i j) (a b : Bool)
    (hi : ∀ t, s i t = a) (hj : ∀ t, s j t = b) :
    w.mat s (some i) (some j) = if a = b then 1 else 0 := by
  rcases cross_order h with ord | ord
  · rw [entry_cross s ord, hi, hj]
    cases a <;> cases b <;> simp [bit]
  · rw [w.symmetry, entry_cross s ord, hi, hj]
    cases a <;> cases b <;> simp [bit]

end Diagram

end MathResearch.Chord
