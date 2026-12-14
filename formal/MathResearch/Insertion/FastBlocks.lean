import MathResearch.Insertion.Tabulate

/-!
# Cached repeat and return scores
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h : ℕ} {w : Word n} {f : Table}

def repeatStep (w : Word n) (f : Table) (v : Grid (Fin n)) (x z : Fin n) :=
  max (if x = z then 1 else 0) (univ.sup fun y =>
    if Follows w x y z ∧ 0 < v x y
    then v x y+1+f (w.l y+1) (w.l z)+f (w.r y+1) (w.r z)
    else 0)

def repeats (w : Word n) (f : Table) :=
  fill letterCache (fun _ y => w.l y) (repeatStep w f) (2*n+1)

theorem repeats_eq (hf : Exact w h f) (x z : Fin n) :
    (repeats w f).get x z = repeatValue w f (w.l z+1) x z := by
  let target := fun i j => repeatValue w f (w.l j+1) i j
  have hs : ∀ i j v, (∀ a b, w.l b < w.l j → v a b = target a b) →
      repeatStep w f v i j = target i j := by
    intro i j v ih
    unfold target repeatStep
    rw [repeatValue]
    congr 1
    apply Finset.sup_congr rfl
    intro y _
    by_cases he : Follows w i y j
    · have e := (repeat_best (x := i) (z := y) hf (Nat.lt_succ_self _)).unique
        (repeat_best hf he.1)
      rw [ih _ _ he.1]
      simp only [target,e]
    · simp [he]
  have hz := w.ordered z
  have hb := w.bounded z
  exact fill_eq (cache := letterCache) (rank := fun _ i => w.l i)
    (step := repeatStep w f) (target := target) letterCache_eq hs
      (i := x) (j := z) (d := 2*n+1) (by dsimp; omega)

def returnStep (w : Word n) (f v : Table) (a b : ℕ) :=
  max (f a b) (univ.sup fun x =>
    if a ≤ w.l x ∧ w.r x < b then f a (w.l x)+1+v (w.l x+1) (w.r x)+f (w.r x+1) b
    else 0)

def width (a b : ℕ) := b-a

@[noinline] def fallback (n : ℕ) (v : Memo ℕ) (f : Table) : Memo ℕ :=
  ⟨fun a b => if b-a ≤ 2*n then v.get a b else f a b⟩

@[noinline] def returns (w : Word n) (f : Table) : Memo ℕ :=
  let v := fill (intervalCache n) width (returnStep w f) (2*n+1)
  fallback n v (fun a b => returnValue w f (b-a+1) a b)

theorem returns_eq (hf : Exact w h f) (a b : ℕ) :
    (returns w f).get a b = returnValue w f (b-a+1) a b := by
  let target := fun i j => returnValue w f (j-i+1) i j
  have hs : ∀ i j v, (∀ a b, width a b < width i j → v a b = target a b) →
      returnStep w f v i j = target i j := by
    intro i j v ih
    unfold target returnStep
    rw [returnValue]
    congr 1
    apply Finset.sup_congr rfl
    intro x _
    by_cases he : i ≤ w.l x ∧ w.r x < j
    · have hx := w.ordered x
      have small : width (w.l x+1) (w.r x) < width i j := by unfold width; omega
      have e := (return_best (a := w.l x+1) (b := w.r x) hf (Nat.lt_succ_self _)).unique
        (return_best hf small)
      rw [ih _ _ small]
      simp only [target,e,width]
    · simp [he]
  simp only [returns, fallback]
  split
  · exact fill_eq (cache := intervalCache n) (rank := width)
      (step := returnStep w f) (target := target) (intervalCache_eq n) hs
        (i := a) (j := b) (d := 2*n+1) (by unfold width; omega)
  · rfl

end MathResearch.Nesting.Word.Intervals
