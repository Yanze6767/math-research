import MathResearch.Rigid.Change
import MathResearch.Chord.Parity

/-!
# A bordered alternating form for a rigid word

Compare Q. Wang (2026, v2.0), Theorems 5.1 and 5.3. In the ordinary
first-visit convention this is equation (11). We obtain the form by
solving binary boundary equations. The index none records the initial
difference. Ordinary indices record the changes at the vertices.
-/

namespace MathResearch.Rigid.Form

open Chord Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Disk ι) (s : Mask ι)

abbrev Vector (ι : Type) := Option ι → Bit

def tailBits (z : Vector ι) : ι → Bit := fun i => z (some i)

def mark (i j : ι) : Bit :=
  before (D.L i) (D.L j) + before (D.R i) (D.L j)

def diff (z : Vector ι) (k : ℕ) : Bit :=
  D.walk (z none) (tailBits z) k

def jump (z : Vector ι) (i : ι) : Bit :=
  diff D z (D.L i + 1) + bit (s i) * tailBits z i

def spread (y : ι → Bit) (i : ι) : Bit :=
  ∑ j, mark D i j * y j

/-- The closing condition is the first coordinate. Each other
coordinate gives the turn condition at one letter. -/
def action (z : Vector ι) : Vector ι
  | none => ∑ j, eval D.matrix (tailBits z) j
  | some i => eval D.matrix (jump D s z) i +
      spread D (eval D.matrix (tailBits z)) i +
      bit (s i) * eval D.matrix (tailBits z) i

def matrix (i j : Option ι) := action D s (point j 1) i

omit [Fintype ι] [DecidableEq ι] in
theorem tail_add (v w : Vector ι) : tailBits (v+w) = tailBits v + tailBits w := rfl

omit [DecidableEq ι] in
theorem jump_add (v w : Vector ι) :
    jump D s (v+w) = jump D s v + jump D s w := by
  funext i
  simp only [jump,diff,Disk.walk,tail_add,Pi.add_apply,mul_add,sum_add_distrib]
  ac_rfl

theorem action_add (v w : Vector ι) : action D s (v+w) = action D s v + action D s w := by
  funext i
  cases i <;>
    simp only [action,tail_add,jump_add,eval_add,Pi.add_apply,spread,mul_add,sum_add_distrib]
  ac_rfl

theorem action_zero : action D s 0 = 0 := by
  have h := action_add D s 0 0
  rw [zero_add,twice_vec] at h
  exact h

theorem action_sum (v : Vector ι) (S : Finset (Option ι)) :
    action D s (∑ j ∈ S, point j (v j)) = ∑ j ∈ S, action D s (point j (v j)) := by
  induction S using Finset.induction_on with
  | empty => simp [action_zero]
  | @insert i T ne ih => rw [sum_insert ne, sum_insert ne, action_add, ih]

theorem action_eval (v : Vector ι) : eval (matrix D s) v = action D s v := by
  have expansion : ∑ j, point j (v j) = v := by
    funext i
    simp [sum_apply,point]
  have a := action_sum D s v univ
  rw [expansion] at a
  funext i
  rw [a, sum_apply]
  refine sum_congr rfl ?_
  intro j _
  have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide +kernel
  rcases bits (v j) with z | u
  · have h : point j (0 : Bit) = 0 := by funext; simp [point]
    rw [z,mul_zero,h,action_zero]; rfl
  · rw [u,mul_one]; rfl

theorem base_column (i : ι) : matrix D s (some i) none = eval D.matrix 1 i := by
  have t : tailBits (point (ι := Option ι) none 1) = 0 := by funext; simp [tailBits,point]
  have j : jump D s (point none 1) = 1 := by
    funext k
    simp [jump,diff,t,point,Disk.walk]
  simp [matrix,action,j,t,spread]

theorem base_diag : matrix D s none none = 0 := by
  have t : tailBits (point (ι := Option ι) none 1) = 0 := by funext; simp [tailBits,point]
  simp [matrix,action,t]

omit [Fintype ι] in
theorem tail_point (i : ι) : tailBits (point (some i) 1) = point i 1 := by
  funext j
  simp [tailBits,point]

theorem base_row (i : ι) : matrix D s none (some i) = eval D.matrix 1 i := by
  simp only [matrix,action,tail_point,eval_point,mul_one]
  unfold eval
  exact sum_congr rfl fun j _ => by rw [D.symmetric j i,Pi.one_apply,mul_one]

theorem jump_point (i j : ι) :
    jump D s (point (some i) 1) j = mark D i j +
      if j = i then 1 + bit (s i) else 0 := by
  unfold jump diff
  rw [tail_point,Disk.L, D.walk_step]
  by_cases e : j = i <;> simp [Disk.walk,point,mul_ite,mark,e,add_assoc]

def crossTerm (i j : ι) := ∑ k, mark D i k * D.matrix k j

theorem core (i j : ι) :
    matrix D s (some i) (some j) = crossTerm D i j + crossTerm D j i +
      D.matrix i j * (1 + (bit (s i) + bit (s j))) := by
  have first : eval D.matrix (jump D s (point (some j) 1)) i =
      crossTerm D j i + D.matrix i j * (1 + bit (s j)) := by
    simp only [eval,jump_point,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,
      sum_ite_eq',mem_univ,↓reduceIte,crossTerm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [D.symmetric i k,mul_comm]
  simp only [matrix, action, first, tail_point,spread,eval_point,mul_one,crossTerm]
  simp only [mul_add,mul_one]
  ac_rfl

theorem diagonal (i : Option ι) : matrix D s i i = 0 := by
  cases i with
  | none => exact base_diag D s
  | some i => simp [core]

theorem symmetric (i j : Option ι) : matrix D s i j = matrix D s j i := by
  cases i with
  | none => cases j <;> simp [base_row,base_column]
  | some i =>
    cases j with
    | none => rw [base_row,base_column]
    | some j =>
      rw [core,core,D.symmetric i j,add_comm (bit (s i)),add_comm (crossTerm D i j)]

theorem even : ∃ g, rank (matrix D s) = 2 * g :=
  even_rank (diagonal D s) (symmetric D s)

end MathResearch.Rigid.Form
