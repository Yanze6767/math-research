import MathResearch.Chord.Prefix

/-!
# The Cohn–Lempel equality in the disk model

M. Cohn and A. Lempel, *Cycle decomposition by disjoint transpositions*
(1972). See also L. Traldi, arXiv:0903.4405v2, Theorem 1.
Here the components are the quotient by the actual boundary steps.
We prove the equality by counting the same colorings in two ways.
-/

namespace MathResearch.Chord.Disk

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Disk ι)

theorem valid_walk (a : Bit) (t : ι → Bit) :
    D.Follows (D.walk a t) ↔ eval D.matrix t = 0 := by
  constructor
  · intro h
    funext i
    have glue : D.walk a t (D.L i) = D.walk a t (D.R i) + t i :=
      (h _ _ (.band i false)).trans (D.walk_step _ _ i true)
    have diff := D.walk_difference a t i
    rw [glue, add_comm (D.walk a t (D.R i)), twice_right] at diff
    exact add_right_cancel (diff.symm.trans (zero_add (t i)).symm)
  · intro h i j step
    cases step with
    | close => rw [D.walk_zero, D.walk_end]
    | straight free => exact (D.walk_straight _ _ free).symm
    | band x s =>
      have eq := D.walk_difference a t x
      rw [h, Pi.zero_apply, zero_add] at eq
      rw [D.walk_step, ← eq]
      cases s
      · change D.walk a t (D.L x) = D.walk a t (D.R x) + _
        rw [add_comm (D.walk a t (D.L x)), twice_left]
      · exact (twice_left _ _).symm

/-- The change vector lies in the kernel and the first bit is free. -/
def kernelEquiv : Bit × ↥(inputsZero D.matrix) ≃ D.Colorings where
  toFun p := ⟨D.walk p.1 p.2.val, (D.valid_walk _ _).mpr (mem_filter.mp p.2.property).2⟩
  invFun c := (c.val 0, ⟨D.changeAt c.val, by
    refine mem_filter.mpr ⟨mem_univ _, (D.valid_walk (c.val 0) _).mp ?_⟩
    rw [D.walk_recover c.property]
    exact c.property⟩)
  left_inv p := by
    apply Prod.ext
    · exact D.walk_zero _ _
    · exact Subtype.ext (D.change_walk _ _)
  right_inv c := Subtype.ext (D.walk_recover c.property)

theorem cohn_lempel :
    D.boundaries = 1 + Nat.log 2 (inputsZero D.matrix).card := by
  have count : 2 ^ D.boundaries = 2 * (inputsZero D.matrix).card := by
    rw [← D.color_count, ← Nat.card_congr D.kernelEquiv, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Bit, ZMod.card]
  have nonzero : (inputsZero D.matrix).card ≠ 0 := by
    have z : (0 : ι → Bit) ∈ inputsZero D.matrix := mem_filter.mpr ⟨mem_univ _, eval_zero _⟩
    exact (card_pos.mpr ⟨_, z⟩).ne'
  have log := congrArg (Nat.log 2) count
  rw [Nat.log_pow (by decide : 1 < 2), mul_comm, Nat.log_mul_base (by decide) nonzero] at log
  omega

theorem boundary_rank : D.boundaries + rank D.matrix = Fintype.card ι + 1 := by
  rw [D.cohn_lempel]
  have := nullity D.matrix
  omega

theorem genus_eq : D.genus = handles D.matrix := by
  have := D.boundary_rank
  unfold genus handles
  omega

end MathResearch.Chord.Disk
