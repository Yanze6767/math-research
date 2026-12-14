import MathResearch.Chord.Boundary

/-!
# Recovering arc colors from changes at band feet

When each foot of band i changes the bit by t i, the color before slot
k is the initial color plus t i for each band straddling k. The gluing
condition at each band is precisely one binary kernel equation.
-/

namespace MathResearch.Chord.Disk

open Finset

variable {ι : Type} [Fintype ι] (D : Disk ι)

def walk (a : Bit) (t : ι → Bit) (k : ℕ) : Bit :=
  a + ∑ i, (before (D.L i) k + before (D.R i) k) * t i

@[simp] theorem walk_zero (a : Bit) (t : ι → Bit) : D.walk a t 0 = a := by
  simp [walk, before]

theorem walk_end (a : Bit) (t : ι → Bit) :
    D.walk a t (D.slots) = a := by
  have foot (i : ι) (s : Bool) : before (D.pos i s) (D.slots) = 1 :=
    if_pos (D.bounds i s)
  simp [walk, L, R, foot]

theorem before_same {i k : ℕ} (ne : i ≠ k) : before i (k+1) = before i k := by
  have e : i < k + 1 ↔ i < k := by omega
  simp [before, e]

theorem walk_straight (a : Bit) (t : ι → Bit) {k : ℕ} (free : ∀ i s, D.pos i s ≠ k) :
    D.walk a t (k + 1) = D.walk a t k := by
  simp only [walk, L, R, before_same (free _ _)]

theorem walk_step (a : Bit) (t : ι → Bit) (i : ι) (s : Bool) :
    D.walk a t (D.pos i s + 1) = D.walk a t (D.pos i s) + t i := by
  classical
  let k := D.pos i s
  let f (z : ℕ) (j : ι) := (before (D.L j) z + before (D.R j) z) * t j
  have dif (j : ι) : f (k+1) j = f k j + if j = i then t i else 0 := by
    by_cases e : j = i
    · subst j
      cases s
      · change (before (D.L i) (D.L i + 1) + before (D.R i) (D.L i + 1)) * t i =
          (before (D.L i) (D.L i) + before (D.R i) (D.L i)) * t i + _
        rw [before_same (D.ends i).symm]
        simp [before, add_mul, add_comm]
      · change (before (D.L i) (D.R i + 1) + before (D.R i) (D.R i + 1)) * t i =
          (before (D.L i) (D.R i) + before (D.R i) (D.R i)) * t i + _
        rw [before_same (D.ends i)]
        simp [before, add_mul]
    · have first : D.L j ≠ k := D.different e _ _
      have last : D.R j ≠ k := D.different e _ _
      simp [f, e, before_same first, before_same last]
  change a + ∑ j, f (k+1) j = (a + ∑ j, f k j) + t i
  simp only [dif, sum_add_distrib, sum_ite_eq', mem_univ, if_true, add_assoc]

/-- The bit by which a coloring changes at the first labeled foot. -/
def changeAt (c : ℕ → Bit) (i : ι) : Bit := c (D.L i) + c (D.L i + 1)

theorem change_walk (a : Bit) (t : ι → Bit) : D.changeAt (D.walk a t) = t := by
  funext i
  simp [changeAt, L, D.walk_step]

theorem walk_recover {c : ℕ → Bit} (h : D.Follows c) :
    D.walk (c 0) (D.changeAt c) = c := by
  funext k
  induction k with
  | zero => exact D.walk_zero _ _
  | succ k ih =>
    by_cases free : ∀ i s, D.pos i s ≠ k
    · rw [D.walk_straight _ _ free, ih]
      exact h _ _ (.straight free)
    · push_neg at free
      obtain ⟨i, s, eq⟩ := free
      subst k
      rw [D.walk_step, ih]
      cases s
      · exact twice_left _ _
      · have e : c (D.L i) = c (D.R i + 1) := h _ _ (.band i false)
        have f : c (D.R i) = c (D.L i + 1) := h _ _ (.band i true)
        change c (D.R i) + (c (D.L i) + c (D.L i + 1)) = c (D.R i + 1)
        rw [← f, e, add_comm _ (c (D.R i)), twice_left]

variable [DecidableEq ι]

theorem walk_difference (a : Bit) (t : ι → Bit) (i : ι) :
    D.walk a t (D.L i) + D.walk a t (D.R i) = eval D.matrix t i + t i := by
  let v k j := (before (D.L j) k + before (D.R j) k) * t j
  have term (j : ι) :
      v (D.L i) j + v (D.R i) j = D.matrix i j * t j + if j = i then t i else 0 := by
    unfold v
    rw [← add_mul]
    change link (D.L i) (D.R i) (D.L j) (D.R j) * t j = _
    rw [D.parity, add_mul]
    by_cases e : j = i <;> simp [e]
  change (a + ∑ j, v (D.L i) j) + (a + ∑ j, v (D.R i) j) = _
  rw [add_add_add_comm, twice, zero_add, ← sum_add_distrib]
  simp only [term, sum_add_distrib, sum_ite_eq', mem_univ, if_true, eval]

end MathResearch.Chord.Disk
