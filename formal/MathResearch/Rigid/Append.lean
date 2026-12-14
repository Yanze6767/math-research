import MathResearch.Rigid.Gap

/-!
# Extending a word by one or two labels

Position zero in the enlarged alphabet is the new label. All old
labels move up by one and retain their two original slot positions.
The slot numbers of all old edge colors are also retained.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {n : ℕ}

/-- Add two visits to free positions, optionally increasing the length. -/
def insertLabel (D : Disk (Fin n)) (x y len : ℕ) (xy : x < y) (yl : y < len)
    (le : D.slots ≤ len) (hx : Free D x) (hy : Free D y) : Disk (Fin (n+1)) where
  slots := len
  pos := Fin.cons (α := fun _ => Bool → ℕ) (fun b => if b then y else x) D.pos
  bounds := by
    intro i a
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; split <;> omega
    | succ i => rw [Fin.cons_succ]; exact lt_of_lt_of_le (D.bounds _ _) le
  distinct := by
    intro i a j b eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero] at eq
        exact ⟨rfl,by cases a <;> cases b <;> simp at eq ⊢ <;> omega⟩
      | succ j =>
        rw [Fin.cons_zero,Fin.cons_succ] at eq
        split at eq
        · exact False.elim (hy j b eq.symm)
        · exact False.elim (hx j b eq.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_succ,Fin.cons_zero] at eq
        split at eq
        · exact False.elim (hy i a eq)
        · exact False.elim (hx i a eq)
      | succ j =>
        rw [Fin.cons_succ,Fin.cons_succ] at eq
        obtain ⟨rfl,rfl⟩ := D.distinct _ _ _ _ eq
        exact ⟨rfl,rfl⟩

theorem free_late (D : Disk (Fin n)) {x : ℕ} (hx : D.slots ≤ x) : Free D x := by
  intro i a
  have := D.bounds i a
  omega

def rest (s : Mask (Fin (n+1))) : Mask (Fin n) := fun i => s i.succ

section Extension

variable {D : Disk (Fin n)} {x y len : ℕ} {xy : x < y} {yl : y < len} {le : D.slots ≤ len}
    {hx : Free D x} {hy : Free D y}

theorem insert_free (k : ℕ) :
    Free (insertLabel D x y len xy yl le hx hy) k ↔ x ≠ k ∧ y ≠ k ∧ Free D k := by
  constructor
  · intro h
    refine ⟨?_,?_,fun i a => ?_⟩
    · simpa [insertLabel] using h 0 false
    · simpa [insertLabel] using h 0 true
    · simpa [insertLabel] using h i.succ a
  · rintro ⟨a,b,c⟩ i j
    cases i using Fin.cases with
    | zero => cases j <;> simp [insertLabel,a,b]
    | succ i => simpa [insertLabel] using c i j

theorem insert_visits (s : Mask (Fin (n+1))) (f : Trace) :
    Visits (insertLabel D x y len xy yl le hx hy) s f ↔
      Turn (s 0) (f x) (f (x+1)) (f y) (f (y+1)) ∧ Visits D (rest s) f := by
  constructor
  · intro h
    constructor
    · simpa [insertLabel,Disk.L,Disk.R] using h 0
    · intro i
      simpa [insertLabel,Disk.L,Disk.R,rest] using h i.succ
  · rintro ⟨a,b⟩ i
    cases i using Fin.cases with
    | zero => simpa [insertLabel,Disk.L,Disk.R] using a
    | succ i => simpa [insertLabel,Disk.L,Disk.R,rest] using b i

end Extension

theorem visits_eq {D : Disk (Fin n)} {s : Mask (Fin n)} {f g : Trace}
    (v : Visits D s f) (h : ∀ k, k ≤ D.slots → g k = f k) : Visits D s g := by
  intro i
  rw [h _ (D.bounds i false).le, h _ (D.bounds i false), h _ (D.bounds i true).le,
    h _ (D.bounds i true)]
  exact v i

/-- Cut a trace after a specified position. -/
def trim (f : Trace) (p : ℕ) : Trace := fun k => f (min k p)

theorem trim_le (f : Trace) {p k : ℕ} (h : k ≤ p) : trim f p k = f k := by
  simp [trim,min_eq_left h]

namespace Gap

variable (W : Gap n)

/-- Replace the old hole by c and append a hole followed by p c p.
In the enlarged alphabet p is 0 and c is 1. -/
def extend : Gap (n+2) where
  word := by
    let K := W.word.slots
    have h : W.hole < K := W.bound
    let V := insertLabel W.word W.hole (K+2) (K+4) (by omega) (by omega) (by omega)
      W.free (free_late _ (by omega))
    have fresh (x : ℕ) (lo : K ≤ x) (ne : K+2 ≠ x) : Free V x :=
      (insert_free _).mpr ⟨by omega,ne,free_late _ lo⟩
    exact insertLabel V (K+1) (K+3) (K+4) (by omega) (by omega) le_rfl
      (fresh _ (by omega) (by omega)) (fresh _ (by omega) (by omega))
  hole := W.word.slots
  bound := by change W.word.slots < W.word.slots + 4; omega
  free := by
    rw [insert_free,insert_free]
    have h := W.bound
    exact ⟨by omega,by omega,by omega,by omega,free_late _ le_rfl⟩

@[simp] theorem extend_slots : W.extend.word.slots = W.word.slots + 4 := rfl
@[simp] theorem extend_hole : W.extend.hole = W.word.slots := rfl

theorem extend_visits (s : Mask (Fin (n+2))) (f : Trace) :
    Visits W.extend.word s f ↔
      Turn (s 0) (f (W.word.slots+1)) (f (W.word.slots+2))
        (f (W.word.slots+3)) (f (W.word.slots+4)) ∧
      Turn (rest s 0) (f W.hole) (f (W.hole+1)) (f (W.word.slots+2))
        (f (W.word.slots+3)) ∧ Visits W.word (rest (rest s)) f := by
  unfold extend
  dsimp only
  rw [insert_visits,insert_visits]

theorem extend_free (k : ℕ) :
    Free W.extend.word k ↔ W.word.slots+1 ≠ k ∧ W.word.slots+3 ≠ k ∧
      W.hole ≠ k ∧ W.word.slots+2 ≠ k ∧ Free W.word k := by
  unfold extend
  dsimp only
  rw [insert_free,insert_free]

theorem open_extend (s : Mask (Fin (n+2))) (f : Trace) :
    W.extend.Open s f ↔
      W.Open (rest (rest s)) (trim f W.word.slots) ∧
      Turn (rest s 0) (f W.hole) (f (W.hole+1)) (f (W.word.slots+2))
        (f (W.word.slots+3)) ∧
      Turn (s 0) (f (W.word.slots+1)) (f (W.word.slots+2))
        (f (W.word.slots+3)) (f (W.word.slots+4)) ∧
      (∀ k, W.word.slots+4 ≤ k → f k = f (W.word.slots+4)) := by
  constructor
  · intro v
    obtain ⟨p,c,w⟩ := (W.extend_visits s f).mp v.visits
    refine ⟨⟨visits_eq w (fun k h => trim_le _ h),?_⟩,c,p,fun _ h => v.after h⟩
    intro k ne free
    by_cases e : k < W.word.slots
    · rw [trim_le f e,trim_le f e.le]
      exact v.straight k e.ne ((W.extend_free _).mpr
        ⟨by omega,by omega,ne.symm,by omega,free⟩)
    · simp only [trim,min_eq_right (show W.word.slots ≤ k+1 by omega),
        min_eq_right (show W.word.slots ≤ k by omega)]
  · rintro ⟨v,c,p,h⟩
    refine ⟨(W.extend_visits _ _).mpr ⟨p,c,
      visits_eq v.visits (fun k h => (trim_le _ h).symm)⟩,?_⟩
    intro k ne free
    obtain ⟨a,b,d,e,m⟩ := (W.extend_free _).mp free
    rw [extend_hole] at ne
    by_cases u : k < W.word.slots
    · simpa only [trim_le f u,trim_le f u.le] using v.straight k d.symm m
    · exact (h _ (by omega)).trans (h _ (by omega)).symm

end Gap

end MathResearch.Rigid
