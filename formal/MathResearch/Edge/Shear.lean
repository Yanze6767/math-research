import MathResearch.Edge.Border

/-!
# Changing the distinguished edge as a change of basis
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

open Form
variable {ι : Type} (a : ι → Bit) (M : Mat (Option ι))
variable [Fintype ι] [DecidableEq ι]

/-- Add a multiple of the first basis vector to each remaining basis vector.
    The diagonal hypothesis below makes the mixed quadratic term zero. -/
def shear (i j : Option ι) : Bit :=
  M i j + M i none * put 0 a j + put 0 a i * M none j

def charge (z : Vector ι) := ∑ j, put 0 a j * z j

def shift (z : Vector ι) : Vector ι := z + point none (charge a z)

omit [Fintype ι] [DecidableEq ι] in
theorem shear_diag (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i) :
    ∀ i, shear a M i i = 0 := by
  intro i
  simp [shear,hd,hs i none,mul_comm (M none i)]

omit [Fintype ι] [DecidableEq ι] in
theorem shear_symm (hs : ∀ i j, M i j = M j i) :
    ∀ i j, shear a M i j = shear a M j i := by
  intro i j
  unfold shear
  rw [hs i j,hs i none,hs j none,mul_comm (M none i),mul_comm (M none j)]
  rw [add_right_comm]

omit [DecidableEq ι] in
theorem charge_tail (z : Vector ι) : charge a z = ∑ j, a j * z (some j) := by
  simp [charge,Fintype.sum_option,put]

@[simp] theorem shift_none (z : Vector ι) :
    shift a z none = z none + ∑ j, a j * z (some j) := by
  simp [shift,point,charge_tail]

@[simp] theorem shift_some (z : Vector ι) (i : ι) : shift a z (some i) = z (some i) := by
  simp [shift,point]

@[simp] theorem shift_twice (z : Vector ι) : shift a (shift a z) = z := by
  funext i
  cases i <;> simp

theorem shear_action (z : Vector ι) (i : Option ι) :
    eval (shear a M) z i = eval M (shift a z) i + put 0 a i * eval M z none := by
  simp only [shift,eval_add,Pi.add_apply,eval_point]
  simp only [eval,shear,charge,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem shift_kernel (hd : M none none = 0) (z : Vector ι) :
    eval (shear a M) z = 0 ↔ eval M (shift a z) = 0 := by
  have main : eval M (shift a z) none = eval M z none := by
    simp [shift,eval_add,hd]
  have top : eval (shear a M) z none = eval M z none := by
    simp [shear_action,main,put]
  constructor
  · intro h
    have e := top.symm.trans (congrFun h none)
    funext i
    simpa [shear_action,e] using congrFun h i
  · intro h
    have e := main.symm.trans (congrFun h none)
    funext i
    simp [shear_action,e,h]

theorem shear_rank (hd : M none none = 0) : rank (shear a M) = rank M := by
  have e : (inputsZero (shear a M)).card = (inputsZero M).card := by
    apply card_bij' (fun z _ => shift a z) (fun z _ => shift a z)
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(shift_kernel a M hd _).mp (mem_filter.mp hz).2⟩
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(shift_kernel a M hd _).mpr
        (by rw [shift_twice];exact (mem_filter.mp hz).2)⟩
    · exact fun z _ => shift_twice a z
    · exact fun z _ => shift_twice a z
  have h := nullity (shear a M)
  rw [e] at h
  have := nullity M
  omega

theorem shear_confined (hd : M none none = 0) :
    confined (shear a M) ↔ ∀ z, eval M z = 0 → shift a z none = 0 := by
  constructor
  · intro h z hz
    apply h
    simp only [shift_kernel a M hd,shift_twice,hz]
  · intro h z hz
    simpa using h (shift a z) ((shift_kernel a M hd z).mp hz)

end MathResearch.Rigid.Edge
