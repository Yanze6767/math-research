import MathResearch.Rigid.Rebuild

/-!
# The exact Euler equation for arbitrary orders and masks

One initial boundary color and a vector in the kernel of the
bordered form parametrize all boundary colorings. The form has
even rank, so every mask has a unique nonnegative integral genus.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Disk ι) (s : Mask ι)

namespace Form

def params (f : Trace) : Vector ι
  | none => side f 0
  | some i => change D f i

theorem params_rebuild (a : Bit) (z : Vector ι) : params D (rebuild D s a z) = z := by
  funext i
  cases i <;> simp [params,side_rebuild,change_rebuild,diff,tailBits]

theorem rebuild_params {f : Trace} (v : Valid D s f) :
    rebuild D s (f 0).1 (params D f) = f := by
  have d : diff D (params D f) = side f := v.recover
  have x : tailBits (params D f) = change D f := rfl
  have matchF (k : ℕ) : forward D s (f 0).1 (params D f) k = (f k).1 := by
    induction k with
    | zero => exact forward_zero _ _ _ _
    | succ k ih =>
      by_cases free : ∀ i j, D.pos i j ≠ k
      · rw [forward_free _ _ _ _ free,ih,v.straight k free]
      · push_neg at free
        obtain ⟨i,b,rfl⟩ := free
        cases b
        · rw [show D.pos i false = D.L i by rfl,forward_first,(v.bits i).2.1,d,x]
          rw [ih]
        · rw [show D.pos i true = D.R i by rfl,forward_second,(v.bits i).2.2.1,d,x]
          rw [ih]
  funext k
  simp [rebuild,matchF,d,side,mix]

theorem zero_params {f : Trace} (v : Valid D s f) :
    params D f ∈ inputsZero (matrix D s) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [action_eval,← rebuild_valid _ _ (f 0).1, rebuild_params D s v]
  exact v

def kernelEquiv : Bit × ↥(inputsZero (matrix D s)) ≃ Colorings D s where
  toFun p := ⟨rebuild D s p.1 p.2.val, by
    rw [rebuild_valid, ← action_eval]
    exact (mem_filter.mp p.2.property).2⟩
  invFun f := ((f.val 0).1,⟨_,zero_params D s f.property⟩)
  left_inv p := Prod.ext (forward_zero D s _ _) (Subtype.ext (params_rebuild D s _ _))
  right_inv f := Subtype.ext (rebuild_params D s f.property)

/-- Boundary count and rank in the rigid model, derived from the
turn equations alone. Compare Wang, Theorem 5.1, equation (8). -/
theorem boundary_rank :
    boundaries D s + rank (matrix D s) = Fintype.card ι + 2 := by
  have eq : 2 ^ boundaries D s = 2 * (inputsZero (matrix D s)).card := by
    rw [← color_count, ← Nat.card_congr (kernelEquiv D s),Nat.card_prod]
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Bit,ZMod.card]
  have nz : (inputsZero (matrix D s)).card ≠ 0 := by
    have z : (0 : Vector ι) ∈ inputsZero (matrix D s) :=
      mem_filter.mpr ⟨mem_univ _,eval_zero (matrix D s)⟩
    exact (card_pos.mpr ⟨_,z⟩).ne'
  have x := congrArg (Nat.log 2) eq
  rw [Nat.log_pow (by decide : 1 < 2),mul_comm,Nat.log_mul_base (by decide) nz] at x
  have y := nullity (matrix D s)
  rw [Fintype.card_option] at y
  omega

end Form

theorem euler : 2 * handles (Form.matrix D s) + boundaries D s = Fintype.card ι + 2 := by
  have := Form.boundary_rank D s
  obtain ⟨g,h⟩ := Form.even D s
  unfold handles
  omega

omit [DecidableEq ι] in
theorem genus_exists_unique : ∃! g, Gives D s g := by
  classical
  refine ⟨_,euler D s,?_⟩
  intro y hy
  unfold Gives at hy
  have := euler D s
  omega

end MathResearch.Rigid
