import MathResearch.Edge.Shear

/-!
# Boundary components and restricted ranks at an arbitrary edge
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

open Form
variable {ι : Type} [Fintype ι] (D : Disk ι) (s : Mask ι) (k : ℕ)

/-- The two arcs at the edge just before position k are on one boundary. -/
def Unifacial : Prop :=
  Quot.mk (Join D s) (k,false) = Quot.mk (Join D s) (k,true)

def straddles (i : ι) : Bit := before (D.L i) k + before (D.R i) k

theorem same_colors :
    Unifacial D s k ↔ ∀ f, Valid D s f → side f k = 0 := by
  classical
  constructor
  · intro h f v
    have e := congrArg ((colorEquiv D s).symm ⟨f,v⟩) h
    change (f k).1 = (f k).2 at e
    exact (congrArg (fun b => b + (f k).2) e).trans (twice _)
  · intro h
    let q := Quot.mk (Join D s) (k,false)
    let g : Components D s → Bit := fun z => if z = q then 0 else 1
    have e := h _ ((colorEquiv D s) g).property
    change g q + g (Quot.mk (Join D s) (k,true)) = 0 at e
    by_contra ne
    have d : Quot.mk (Join D s) (k,true) ≠ q := Ne.symm ne
    simp [g,d] at e

variable [DecidableEq ι]

def cut : Mat ι := inside (shear (straddles D k) (matrix D s))

theorem shift_diff (z : Vector ι) : shift (straddles D k) z none = diff D z k := by
  rw [shift_none]
  rfl

theorem unifacial_iff :
    Unifacial D s k ↔ confined (shear (straddles D k) (matrix D s)) := by
  rw [same_colors,shear_confined _ _ (base_diag D s)]
  constructor
  · intro h z hz
    have v := (rebuild_valid D s 0 z).mpr ((action_eval D s z).symm.trans hz)
    rw [shift_diff,← side_rebuild D s 0 z]
    exact h _ v
  · intro h f v
    have hz := h (params D f) (mem_filter.mp (zero_params D s v)).2
    rw [shift_diff,← side_rebuild D s (f 0).1 (params D f),rebuild_params D s v] at hz
    exact hz

theorem cut_rank :
    (Unifacial D s k ↔ rank (matrix D s) = rank (cut D s k) + 2) ∧
    (¬Unifacial D s k ↔ rank (matrix D s) = rank (cut D s k)) := by
  have b := border_rank _ (shear_diag (straddles D k) _ (diagonal D s) (symmetric D s))
    (shear_symm (straddles D k) _ (symmetric D s))
  rw [shear_rank _ _ (base_diag D s),← unifacial_iff] at b
  exact b

theorem cut_handles {g : ℕ} (hg : Gives D s g) :
    (Unifacial D s k ↔ g = handles (cut D s k) + 1) ∧
    (¬Unifacial D s k ↔ g = handles (cut D s k)) := by
  have eq : rank (matrix D s) = 2*g := by
    have := boundary_rank D s
    unfold Gives at hg
    omega
  obtain ⟨a,b⟩ := cut_rank D s k
  rw [eq] at a b
  unfold handles
  by_cases h : Unifacial D s k
  · have := a.mp h
    simp only [h,not_true_eq_false,true_iff,false_iff];omega
  · have := b.mp h
    simp only [h,not_false_eq_true,true_iff,false_iff];omega

theorem cut_formula (i j : ι) :
    cut D s k i j = matrix D s (some i) (some j) +
      eval D.matrix 1 i * straddles D k j +
      straddles D k i * eval D.matrix 1 j := by
  simp [cut,inside,shear,put,base_column,base_row]

end MathResearch.Rigid.Edge
