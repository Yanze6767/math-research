import MathResearch.Edge.Space

/-!
# The edge-dependent pairs in a fixed vector-space model
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

open Form
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid V]
variable {D : Disk ι}

def chooseRow (p : ι → Bool → V) (s : Mask ι) (i : ι) := p i (s i)

/-- Any realization of Wang's bordered Gram matrices. Compression is
    optional. The explicit realization valid for every word is in Lift. -/
structure Model (D : Disk ι) (V : Type) [AddCommMonoid V] where
  form : Pairing V
  t : V
  p : ι → Bool → V
  realizes : ∀ s : Mask ι, gram form (first (chooseRow p s) t) = matrix D s

namespace Model

variable (B : Model D V) (s : Mask ι) (k : ℕ)

def pair (i : ι) (b : Bool) := B.p i b + times (straddles D k i) B.t

theorem root : B.form.k B.t B.t = 0 := by
  let s : Mask ι := fun _ => false
  exact (congrFun (congrFun (B.realizes s) none) none).trans (base_diag D s)

theorem row_t (i : ι) :
    B.form.k (B.p i (s i)) B.t = eval D.matrix 1 i :=
  (congrFun (congrFun (B.realizes s) (some i)) none).trans (base_column D s i)

theorem t_pair (i : ι) :
    B.form.k B.t (B.pair k i (s i)) = eval D.matrix 1 i := by
  rw [pair,B.form.add,B.form.times,B.root,zero_mul,add_zero,B.form.symm, B.row_t]

theorem pair_gram : gram B.form (chooseRow (B.pair k) s) = cut D s k := by
  funext i j
  have main : B.form.k (B.p i (s i)) (B.p j (s j)) = matrix D s (some i) (some j) :=
    congrFun (congrFun (B.realizes s) (some i)) (some j)
  change B.form.k (B.pair k i (s i)) (B.pair k j (s j)) = _
  rw [pair, B.form.left_add, B.form.symm (times _ _),B.form.times,
    B.form.symm _ B.t,B.t_pair, pair, B.form.add, B.form.times, B.row_t, main,cut_formula,
    mul_comm (eval D.matrix 1 j)]

theorem full_gram :
    gram B.form (first (chooseRow (B.pair k) s) B.t) =
    shear (straddles D k) (matrix D s) := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => simp [first,gram,shear,put,B.root,base_diag]
    | some j =>
      change B.form.k B.t (B.pair k j (s j)) = _
      simp [B.t_pair,shear,put,base_row,base_diag]
  | some i =>
    cases j with
    | none =>
      change B.form.k (B.pair k i (s i)) B.t = _
      rw [B.form.symm]
      simp [B.t_pair,shear,put,base_column,base_diag]
    | some j => exact congrFun (congrFun (B.pair_gram s k) i) j

variable [DecidableEq V]

def state := space (chooseRow (B.pair k) s)

theorem state_height : height B.form (B.state s k) = handles (cut D s k) := by
  rw [state,height,← gram_rank,B.pair_gram];rfl

theorem extended_height : height B.form (plus (B.state s k) B.t) = handles (matrix D s) := by
  rw [state,height,← space_first,← gram_rank,B.full_gram,shear_rank _ _ (base_diag D s)]
  rfl

theorem state_gives : Gives D s (height B.form (plus (B.state s k) B.t)) := by
  rw [B.extended_height]
  exact euler D s

theorem state_types :
    (Unifacial D s k ↔ height B.form (plus (B.state s k) B.t) = height B.form (B.state s k)+1) ∧
    (¬Unifacial D s k ↔ height B.form (plus (B.state s k) B.t) = height B.form (B.state s k)) := by
  rw [B.state_height]
  exact cut_handles D s k (B.state_gives s k)

end Model
end MathResearch.Rigid.Edge
