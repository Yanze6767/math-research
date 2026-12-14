import MathResearch.Insertion.Timing

/-!
# Insert a fresh letter in two gaps and compute exactly which arrows change
-/

namespace MathResearch.Nesting.Word

open Finset
/-- A gap counts the old positions strictly to its left. The gaps may coincide. -/
structure Gaps (n : ℕ) where
  p : ℕ
  q : ℕ
  order : p ≤ q
  bound : q ≤ 2*n

variable {n : ℕ} (w : Word n) (g : Gaps n)

def Gaps.shift (g : Gaps n) (i : ℕ) :=
  i + (if g.p ≤ i then 1 else 0) + (if g.q ≤ i then 1 else 0)

theorem Gaps.lt (i j : ℕ) : g.shift i < g.shift j ↔ i < j := by
  unfold shift
  split_ifs <;> omega

theorem Gaps.inj (i j : ℕ) (h : g.shift i = g.shift j) : i = j := by
  have := g.lt i j
  have := g.lt j i
  omega

theorem Gaps.ne_first (i : ℕ) : g.shift i ≠ g.p := by
  have := g.order
  unfold shift
  split_ifs <;> omega

theorem Gaps.ne_second (i : ℕ) : g.shift i ≠ g.q+1 := by
  have := g.order
  unfold shift
  split_ifs <;> omega

/-- The fresh label is 0. Old labels are lifted by Fin.succ. -/
def augment : Word (n+1) where
  l := Fin.cons g.p (fun i => g.shift (w.l i))
  r := Fin.cons (g.q+1) (fun i => g.shift (w.r i))
  ordered := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using Nat.lt_succ_of_le g.order
    | succ i => simpa using (g.lt _ _).mpr (w.ordered i)
  bounded := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      have := g.bound
      omega
    | succ i =>
      rw [Fin.cons_succ]
      have := w.bounded i
      unfold Gaps.shift
      split_ifs <;> omega
  left_unique := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact fun _ => trivial
    · exact fun h => False.elim (g.ne_first _ h.symm)
    · exact fun h => False.elim (g.ne_first _ h)
    · exact fun h => congrArg Fin.succ (w.left_unique _ _ (g.inj _ _ h))
  right_unique := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact fun _ => trivial
    · exact fun h => False.elim (g.ne_second _ h.symm)
    · exact fun h => False.elim (g.ne_second _ h)
    · exact fun h => congrArg Fin.succ (w.right_unique _ _ (g.inj _ _ h))
  separate := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · have := g.order
      omega
    · exact Ne.symm (g.ne_first _)
    · exact g.ne_second _
    · exact fun h => w.separate _ _ (g.inj _ _ h)

/-- The fresh letter has an arrow to x if one of its old endpoints lies
    in the half-open interval between the two gaps. -/
def fromNew (x : Fin n) : Prop :=
  (g.p ≤ w.l x ∧ w.l x < g.q) ∨ (g.p ≤ w.r x ∧ w.r x < g.q)

/-- The old letter x has an arrow to the fresh letter if one of the two
    gaps lies strictly between the endpoints of x. -/
def toNew (x : Fin n) : Prop :=
  (w.l x < g.p ∧ g.p ≤ w.r x) ∨ (w.l x < g.q ∧ g.q ≤ w.r x)

@[simp] theorem augment_old (x y : Fin n) :
    (w.augment g).Hits x.succ y.succ ↔ w.Hits x y := by
  simp [Hits, augment, Gaps.lt]

@[simp] theorem augment_from (x : Fin n) :
    (w.augment g).Hits 0 x.succ ↔ w.fromNew g x := by
  have := g.order
  simp only [Hits, augment, Fin.cons_zero, Fin.cons_succ, fromNew, Gaps.shift]
  split_ifs <;> omega

@[simp] theorem augment_to (x : Fin n) :
    (w.augment g).Hits x.succ 0 ↔ w.toNew g x := by
  have := g.order
  simp only [Hits, augment, Fin.cons_zero, Fin.cons_succ, toNew, Gaps.shift]
  split_ifs <;> omega

theorem augment_restrict : w.Restriction (w.augment g) (Fin.succEmb n) := by
  constructor
  · exact w.augment_old g
  · intro i j
    change (w.augment g).Contains i.succ j.succ ↔ w.Contains i j
    simp [Contains, augment, Gaps.lt]

end MathResearch.Nesting.Word
