import MathResearch.Chord.Mixed

/-!
# Bands with both feet on the inner side

Only inner feet strictly inside the interval can interlace it. These
local formulas implement the separated-triple test without making any
assumptions about crossings among the other bands.
-/

namespace MathResearch.Chord

theorem link_inner {n a b c d : ℕ} (ab : a < b) (hb : b < 2*n) (hc : c < 2*n)
    (hd : d < 2*n) (ac : a ≠ c) (ad : a ≠ d) (s t : Bool) :
    link (foldPos n false a) (foldPos n false b) (foldPos n s c) (foldPos n t d) =
      (if s = false ∧ a < c ∧ c < b then 1 else 0) +
      (if t = false ∧ a < d ∧ d < b then 1 else 0) := by
  have one (x : ℕ) (hx : x < 2*n) (ax : a ≠ x) (u : Bool) :
      before (foldPos n u x) (foldPos n false a) + before (foldPos n u x) (foldPos n false b) =
        if u = false ∧ a < x ∧ x < b then 1 else 0 := by
    cases u <;> simp [foldPos, before] <;> split_ifs <;> first | omega | simp
  rw [link, add_add_add_comm, one c hc ac s, one d hd ad t]

namespace Diagram

variable {n : ℕ} {w : Diagram n} {s : Choice n} {i j : Fin n}

theorem inner_entry (ne : i ≠ j) (fi : s i false = false) (ri : s i true = false) :
    w.mat s (some i) (some j) =
      (if s j false = false ∧ w.l i < w.l j ∧ w.l j < w.r i then 1 else 0) +
      (if s j true = false ∧ w.l i < w.r j ∧ w.r j < w.r i then 1 else 0) := by
  rw [w.entry s ne, fi, ri]
  exact link_inner (w.ordered i) (w.bounded i) (lt_trans (w.ordered j) (w.bounded j))
    (w.bounded j) (mt (w.left_unique i j) ne) (w.separate i j) _ _

theorem inner_misses (fi : s i false = false) (ri : s i true = false)
    (out : w.Outside i j) : w.mat s (some i) (some j) = 0 := by
  by_cases e : i = j
  · subst j; exact w.diag _ _
  rw [inner_entry e fi ri]
  have := w.ordered j
  unfold Outside Nesting.Word.Contains at out
  split_ifs <;> first | omega | simp

theorem inner_outer (ne : i ≠ j) (fi : s i false = false) (ri : s i true = false)
    (fj : s j false = true) (rj : s j true = true) : w.mat s (some i) (some j) = 0 := by
  simp [inner_entry ne fi ri, fj, rj]

theorem inner_contains (fi : s i false = false) (ri : s i true = false)
    (fj : s j false = false) (inside : w.Contains i j) :
    w.mat s (some i) (some j) = if s j true then 1 else 0 := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ inside.1
  rw [inner_entry ne fi ri, fj]
  cases s j true <;> simp [inside.1, inside.2, lt_trans (w.ordered j) inside.2,
    lt_trans inside.1 (w.ordered j)]

theorem isolated_of_row (h : ∀ a, w.mat s i' a = 0) : Isolated (w.mat s) i' :=
  fun a => ⟨(w.symmetry s a i').trans (h a), h a⟩

end Diagram

end MathResearch.Chord
