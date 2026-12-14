import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting outputs of a binary matrix

The base-two logarithm of the image size is the binary rank. We work
directly with the finite image. This keeps the rank arguments independent
of any implementation of Gaussian elimination.
-/

namespace MathResearch.Chord

open Finset

abbrev Bit := ZMod 2
abbrev Mat (ι : Type) := ι → ι → Bit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[simp] theorem twice (x : Bit) : x + x = 0 := CharTwo.add_self_eq_zero x

@[simp] theorem twice_left (x y : Bit) : x + (x + y) = y := by
  rw [← add_assoc, twice, zero_add]

@[simp] theorem twice_right (x y : Bit) : x + y + y = x := by
  rw [add_assoc, twice, add_zero]

def eval (M : Mat ι) (v : ι → Bit) (i : ι) : Bit := ∑ j, M i j * v j

def outputs (M : Mat ι) : Finset (ι → Bit) := univ.image (eval M)

def inputsZero (M : Mat ι) : Finset (ι → Bit) := univ.filter (fun v => eval M v = 0)

def rank (M : Mat ι) : ℕ := Nat.log 2 (outputs M).card

def handles (M : Mat ι) : ℕ := rank M / 2

def point (x : ι) (a : Bit) (i : ι) : Bit := if i = x then a else 0

theorem mem_outputs {M : Mat ι} {f : ι → Bit} :
    f ∈ outputs M ↔ ∃ v, eval M v = f := by
  simp [outputs]

theorem eval_mem (M : Mat ι) (v : ι → Bit) : eval M v ∈ outputs M :=
  mem_outputs.mpr ⟨v, rfl⟩

theorem output_pos (M : Mat ι) : 0 < (outputs M).card :=
  card_pos.mpr ⟨_, eval_mem M 0⟩

omit [DecidableEq ι] in
@[simp] theorem eval_zero (M : Mat ι) : eval M 0 = 0 := by
  ext i
  simp [eval]

@[simp] theorem eval_point (M : Mat ι) (x : ι) (a : Bit) (i : ι) :
    eval M (point x a) i = M i x * a := by
  simp [eval, point, mul_ite]

omit [DecidableEq ι] in
theorem eval_add (M : Mat ι) (u v : ι → Bit) :
    eval M (u + v) = eval M u + eval M v := by
  ext i
  simp [eval, mul_add, sum_add_distrib]

omit [DecidableEq ι] [Fintype ι] in
theorem twice_vec (v : ι → Bit) : v + v = 0 := by
  funext i
  simp

/-- One representative of each attainable output, paired with every
input of output zero, parametrizes all inputs bijectively. -/
theorem image_times_kernel (M : Mat ι) :
    (outputs M).card * (inputsZero M).card = 2 ^ Fintype.card ι := by
  classical
  have existsRep (f : ↥(outputs M)) : ∃ v, eval M v = f.val := mem_outputs.mp f.property
  obtain ⟨rep, good⟩ := Classical.axiomOfChoice existsRep
  let fwd : ↥(outputs M) × ↥(inputsZero M) → (ι → Bit) := fun p => rep p.1 + p.2.val
  have ev (p : ↥(outputs M) × ↥(inputsZero M)) : eval M (fwd p) = p.1.val := by
    have z := (mem_filter.mp p.2.property).2
    simp only [fwd, eval_add, good, z, add_zero]
  have inj : Function.Injective fwd := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have xy : x = y := Subtype.ext ((ev (x,u)).symm.trans ((congrArg (eval M) h).trans (ev (y,v))))
    subst y
    have : u = v := Subtype.ext (add_left_cancel (show rep x + u.val = rep x + v.val from h))
    exact this ▸ rfl
  have surj : Function.Surjective fwd := by
    intro v
    let x : ↥(outputs M) := ⟨eval M v, eval_mem M v⟩
    have hv : rep x + v ∈ inputsZero M := by
      apply mem_filter.mpr
      exact ⟨mem_univ _, by rw [eval_add, good]; exact twice_vec _⟩
    refine ⟨(x, ⟨_, hv⟩), ?_⟩
    change rep x + (rep x + v) = v
    rw [← add_assoc, twice_vec, zero_add]
  have c := Fintype.card_congr (Equiv.ofBijective fwd ⟨inj, surj⟩)
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Bit, ZMod.card] using c

theorem outputs_power (M : Mat ι) : (outputs M).card = 2 ^ rank M := by
  have div : (outputs M).card ∣ 2 ^ Fintype.card ι := ⟨_, (image_times_kernel M).symm⟩
  obtain ⟨r, _, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  unfold rank
  rw [eq, Nat.log_pow (by decide : 1 < 2)]

theorem nullity (M : Mat ι) :
    rank M + Nat.log 2 (inputsZero M).card = Fintype.card ι := by
  have div : (inputsZero M).card ∣ 2 ^ Fintype.card ι := by
    rw [← image_times_kernel M]
    exact dvd_mul_left _ _
  obtain ⟨k, _, ek⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have prod := image_times_kernel M
  rw [outputs_power M, ek, ← pow_add] at prod
  rw [ek, Nat.log_pow (by decide : 1 < 2)]
  simpa only [Nat.log_pow (by decide : 1 < 2)] using congrArg (Nat.log 2) prod

end MathResearch.Chord
