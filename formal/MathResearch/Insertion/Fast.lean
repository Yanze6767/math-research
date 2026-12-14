import MathResearch.Insertion.FastBlocks

/-!
# An executable cached implementation of the index recurrence
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h : ℕ} {w : Word n} {f : Table}

/-- The inner scan runs at most once because left endpoints are distinct. -/
def boundary (w : Word n) (f : Table) (v : Grid (Fin n)) (a b : ℕ) :=
  univ.sup fun x => if w.l x = a then
    univ.sup fun y =>
      if w.r y+1 = b ∧ 0 < v x y then v x y + f (w.l y+1) (w.r x) else 0
    else 0

theorem boundary_eq (hf : Exact w h f) (a b : ℕ) :
    boundary w f (repeats w f).get a b = lastRepeat w f a b := by
  apply Finset.sup_congr rfl
  intro x _
  by_cases hx : w.l x = a
  · rw [if_pos hx]
    apply Finset.sup_congr rfl
    intro y _
    simp [hx,repeats_eq hf]
  · rw [if_neg hx]
    symm
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro y _
    simp [hx]

def forestStep (w : Word n) (f : Table) (r : Grid (Fin n)) (t v : Table) (a b : ℕ) :=
  max (t a b)
    (max (boundary w f r a b)
      ((range b).sup fun c => if a < c then v a c + v c b else 0))

@[noinline] def advance (w : Word n) (f : Table) : Memo ℕ :=
  let step := forestStep w f (repeats w f).get (returns w f).get
  let v := fill (intervalCache n) width step (2*n+1)
  fallback n v (fun a b => forestValue w f (b-a+1) a b)

theorem advance_eq (hf : Exact w h f) (a b : ℕ) :
    (advance w f).get a b = forestValue w f (b-a+1) a b := by
  let target := fun i j => forestValue w f (j-i+1) i j
  let step := forestStep w f (repeats w f).get (returns w f).get
  have hs : ∀ i j v, (∀ a b, width a b < width i j → v a b = target a b) →
      step v i j = target i j := by
    intro i j v ih
    unfold target step forestStep
    rw [forestValue, returns_eq hf, boundary_eq hf]
    congr 2
    apply Finset.sup_congr rfl
    intro c hc
    have cj := mem_range.mp hc
    by_cases he : i < c
    · have left : width i c < width i j := by unfold width; omega
      have right : width c j < width i j := by unfold width; omega
      have l := (forest_best (a := i) (b := c) hf (Nat.lt_succ_self _)).unique
        (forest_best hf left)
      have r := (forest_best (a := c) (b := j) hf (Nat.lt_succ_self _)).unique
        (forest_best hf right)
      rw [ih _ _ left, ih _ _ right]
      simp only [target,l,r,width]
    · simp [he]
  simp only [advance, fallback]
  split
  · exact fill_eq (cache := intervalCache n) (rank := width)
      (step := step) (target := target) (intervalCache_eq n) hs
        (i := a) (j := b) (d := 2*n+1) (by unfold width; omega)
  · rfl

@[noinline] def record (n h prev : ℕ) (next : Memo ℕ) : Table × ℕ :=
  (next.get,max (next.get 0 (2*n) - (h+1)) prev)

/-- One previous layer and the best saving encountered so far. -/
def run (w : Word n) : ℕ → Table × ℕ
  | 0 => (fun _ _ => 0, 0)
  | h+1 =>
    let prev := run w h
    record n h prev.2 (advance w prev.1)

theorem run_eq (w : Word n) (d : ℕ) :
    (run w d).1 = table w d ∧
    (run w d).2 = (range (d+1)).sup (fun h => table w h 0 (2*n) - h) := by
  induction d with
  | zero =>
    refine ⟨rfl,?_⟩
    simp [run, table]
  | succ d ih =>
    have hn : (advance w (run w d).1).get = table w (d+1) := by
      rw [ih.1]
      funext i j
      exact advance_eq (table_exact w d) i j
    refine ⟨hn,?_⟩
    rw [run,record,range_add_one,sup_insert]
    simp only [hn, ih.2]

def fastIndex (w : Word n) := n - (run w n).2

theorem fast_correct (w : Word n) : w.HasIndex (fastIndex w) := by
  rw [fastIndex, (run_eq w n).2]
  exact index_correct w

end MathResearch.Nesting.Word.Intervals
