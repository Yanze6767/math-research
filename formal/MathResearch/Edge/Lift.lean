import MathResearch.Edge.Model

/-!
# The paired row lift of an interlacement factorization
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

/- Wang, v2.0, Theorems 5.3 and 6.1, equations (11)--(13) and (20).
   We allow either a compressed factorization or the identity coordinates. -/

open Form
variable {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid W]

def doubled (J : Pairing W) : Pairing (W × W) where
  k x y := J.k x.1 y.2 + J.k x.2 y.1 + J.k x.2 y.2
  symm x y := by
    rw [J.symm x.1 y.2, J.symm x.2 y.1,J.symm x.2 y.2,add_comm (J.k y.2 x.1)]
  add x y z := by
    simp only [Prod.fst_add,Prod.snd_add,J.add]
    rw [add_add_add_comm (J.k x.1 _),add_add_add_comm]

variable (D : Disk ι) (C : ι → W) (J : Pairing W)

def rootRow : W × W := (combo C 1,0)

def vertexRow (i : ι) (b : Bool) : W × W :=
  (combo C (mark D i) + times (bit b) (C i), C i)

variable (h : gram J C = D.matrix)
include h

theorem factor_eq (i j : ι) : J.k (C i) (C j) = D.matrix i j :=
  congrFun (congrFun h i) j

theorem gram_root (i : ι) (b : Bool) :
    (doubled J).k (vertexRow D C i b) (rootRow C) = eval D.matrix 1 i := by
  simp [doubled,vertexRow,rootRow,pairing_combo,factor_eq D C J h,eval]

theorem gram_part (i j : ι) (b : Bool) :
    J.k (C i) (vertexRow D C j b).1 =
    crossTerm D j i + D.matrix i j * bit b := by
  simp only [vertexRow,J.add,pairing_combo,J.times,factor_eq D C J h]
  congr 1
  exact sum_congr rfl fun k _ => by rw [D.symmetric i k,mul_comm]

theorem gram_rows (s : Mask ι) (i j : ι) :
    (doubled J).k (vertexRow D C i (s i)) (vertexRow D C j (s j)) =
    matrix D s (some i) (some j) := by
  change J.k (vertexRow D C i (s i)).1 (C j) +
    J.k (C i) (vertexRow D C j (s j)).1 + J.k (C i) (C j) = _
  rw [J.symm (vertexRow D C i (s i)).1,gram_part D C J h,gram_part D C J h,
    factor_eq D C J h, D.symmetric j i,core]
  simp only [mul_add,mul_one]
  ac_rfl

def fromFactor : Model D (W × W) where
  form := doubled J
  t := rootRow C
  p := vertexRow D C
  realizes s := by
    funext i j
    cases i with
    | none =>
      cases j with
      | none => simp [gram,first,doubled,rootRow,base_diag]
      | some j =>
        rw [gram,(doubled J).symm,base_row]
        exact gram_root D C J h j _
    | some i =>
      cases j with
      | none =>
        rw [base_column]
        exact gram_root D C J h i _
      | some j => exact gram_rows D C J h s i j

omit h

def direct : Pairing (ι → Bit) where
  k x y := ∑ i, eval D.matrix y i * x i
  symm x y := by
    simp only [eval,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [D.symmetric i j,mul_right_comm]
  add x y z := by simp [eval_add,add_mul,sum_add_distrib]

theorem direct_gram : gram (direct D) (fun i => point i 1) = D.matrix := by
  funext i j
  simp [gram,direct,eval_point,point,mul_ite]

def standard : Model D ((ι → Bit) × (ι → Bit)) :=
  fromFactor D _ _ (direct_gram D)

end MathResearch.Rigid.Edge
