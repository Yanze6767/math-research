import MathResearch.Edge.Question

/-!
# Unifacial edges in genus one
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

open Form
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : Disk ι} {s : Mask ι} {k : ℕ}

def parity (D : Disk ι) := eval D.matrix 1

theorem zero_one (b : Bit) : b = 0 ∨ b = 1 := (by decide +kernel : ∀ u : Bit, u = 0 ∨ u = 1) b

theorem parity_total (D : Disk ι) : ∑ i, parity D i = 0 := by
  have a (A : Finset ι) : ∑ i ∈ A, ∑ j ∈ A, D.matrix i j = 0 := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i S ne ih =>
      have eq : ∑ j ∈ S, D.matrix j i = ∑ j ∈ S, D.matrix i j :=
        sum_congr rfl fun j _ => D.symmetric _ _
      simp only [sum_insert ne,D.diagonal,zero_add,sum_add_distrib,ih,eq,add_zero,twice]
  simpa [parity,eval] using a univ

theorem degree_nonzero (h : Unifacial D s k) : parity D ≠ 0 := by
  intro hz
  unfold parity at hz
  have e : eval (matrix D s) (point none 1) = 0 := by
    funext i
    cases i with
    | none => simp [base_diag]
    | some i => simp [base_column,hz]
  have c := (shear_confined _ _ (base_diag D s)).mp ((unifacial_iff D s k).mp h) _ e
  simp [point] at c

theorem odd_elsewhere (hn : parity D ≠ 0) (i : ι) :
    ∃ j, j ≠ i ∧ parity D j = 1 := by
  by_contra! h
  have e (j) (hj : j ≠ i) : parity D j = 0 := (zero_one _).resolve_right (h j hj)
  have s : ∑ j, parity D j = parity D i :=
    sum_eq_single i (fun j _ hj => e j hj) (by simp)
  apply hn
  funext j
  by_cases he : j = i
  · rw [he,← s,parity_total];rfl
  · exact e j he

theorem matrix_rank_zero {M : Mat ι} (h : rank M = 0) : M = 0 := by
  have card : (outputs M).card = 1 := by rw [outputs_power,h,pow_zero]
  obtain ⟨u,hu⟩ := card_eq_one.mp card
  have eq (z : ι → Bit) : eval M z = u := mem_singleton.mp (hu ▸ eval_mem M z)
  have zero := eq 0
  rw [eval_zero] at zero
  funext i j
  simpa [← zero] using congrFun (eq (point j 1)) i

theorem one_cut_zero (h : Unifacial D s k) (g : Gives D s 1) : cut D s k = 0 := by
  have a := (cut_rank D s k).1.mp h
  have b := boundary_rank D s
  unfold Gives at g
  apply matrix_rank_zero
  omega

theorem head_eq {z : Vector ι} (h : eval (shear (straddles D k) (matrix D s)) z = 0) (j : ι) :
    parity D j * z none + eval (cut D s k) (tailBits z) j = 0 := by
  have eq : shear (straddles D k) (matrix D s) (some j) none = parity D j := by
    simp [shear,put,base_diag,base_column,parity]
  have e := congrFun h (some j)
  rw [eval,Fintype.sum_option,eq] at e
  exact e

theorem unifacial_of_zero (p : parity D ≠ 0) (h : cut D s k = 0) :
    Unifacial D s k ∧ Gives D s 1 := by
  have o : Unifacial D s k := by
    rw [unifacial_iff]
    intro z hz
    have ex : ∃ i, parity D i ≠ 0 := by
      by_contra! h'
      exact p (funext h')
    obtain ⟨i,hi⟩ := ex
    have e := head_eq hz i
    simpa [h,eval,(zero_one _).resolve_left hi] using e
  have eq : handles (cut D s k) = 0 := by
    have z : outputs (0 : Mat ι) = {0} := by
      have hz (v : ι → Bit) : eval 0 v = 0 := by funext i;simp [eval]
      ext x
      simp [mem_outputs,hz,eq_comm]
    simp [h,handles,rank,z]
  have a := (cut_handles D s k (euler D s)).1.mp o
  rw [eq] at a
  exact ⟨o, (gives_eq _ s).mpr a⟩

end MathResearch.Rigid.Edge
