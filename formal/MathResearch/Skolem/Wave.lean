import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# A finite difference equation for two even distances
-/

namespace MathResearch.Skolem.Wave

open Finset

abbrev F := ZMod 2
abbrev Plane := ℤ → ℤ → F

@[simp] theorem twice (x : F) : x + x = 0 := (by decide +kernel : ∀ a : F, a + a = 0) x

def hit (x y : ℤ) : F := if x = y then 1 else 0
def pulse (r i : ℤ) : F := hit i r + hit i (-r)

def source (a i : ℤ) := pulse a i + pulse (a-1) i

def step (f : Plane) (i j : ℤ) :=
  f i (j-1) + f i (j+1) + (f (i-1) j + f (i+1) j)

def travel (a t i : ℤ) := pulse (a+t-1) i + pulse (a-t) i

def front (a b : ℤ) : Plane := fun i j => if j < b then travel a (b-j) i else 0

def solution (a b : ℤ) : Plane := fun i j => front a b i j + front b a i j

theorem shift (r i : ℤ) :
    pulse r (i-1) + pulse r (i+1) = pulse (r+1) i + pulse (r-1) i := by
  have eq1 (x : ℤ) : hit (i-1) x = hit i (x+1) := by
    unfold hit
    simp only [show i-1 = x ↔ i = x+1 by omega]
  have eq2 (x : ℤ) : hit (i+1) x = hit i (x-1) := by
    unfold hit
    simp only [show i+1 = x ↔ i = x-1 by omega]
  simp only [pulse,eq1,eq2,show -r+1 = -(r-1) by omega,show -r-1 = -(r+1) by omega]
  ac_rfl

theorem travels (a t i : ℤ) :
    travel a t (i-1) + travel a t (i+1) = travel a (t+1) i + travel a (t-1) i := by
  unfold travel
  rw [add_add_add_comm,shift,shift]
  simp only [show a+t-1+1 = a+(t+1)-1 by omega, show a+t-1-1 = a+(t-1)-1 by omega,
    show a-t+1 = a-(t-1) by omega, show a-t-1 = a-(t+1) by omega]
  ac_rfl

@[simp] theorem travel_one (a i : ℤ) : travel a 1 i = source a i := by simp [travel,source]

@[simp] theorem travel_zero (a i : ℤ) : travel a 0 i = source a i := by
  simp [travel,source,add_comm]

theorem source_pos {b j : ℤ} (hb : 0 < b) (hj : 0 < j) :
    source b j = hit j b + hit j (b-1) := by
  have h : j ≠ -b := by omega
  have h' : j ≠ 1-b := by omega
  simp [source,pulse,hit,h,h']

theorem propagator {a b i j : ℤ} (hb : 0 < b) (hj : 0 < j) :
    step (front a b) i j = source a i * source b j := by
  rw [source_pos hb hj]
  unfold step front hit
  by_cases e : j = b
  · subst j
    simp [show b-1 < b by omega,show ¬b+1 < b by omega,show b ≠ b-1 by omega]
  by_cases h : j < b
  · rw [if_pos (by omega : j-1 < b),if_pos h,if_pos h,travels,
      show b-(j-1) = b-j+1 by omega,show b-(j+1) = b-j-1 by omega]
    by_cases h' : j = b-1
    · rw [if_neg (by omega : ¬j+1 < b),if_neg e,if_pos h',show b-j = 1 by omega]
      simp [← add_assoc]
    · rw [if_pos (by omega : j+1 < b),if_neg e,if_neg h']
      simp
  · simp [h,e,show ¬j-1 < b by omega,show ¬j+1 < b by omega,show j ≠ b-1 by omega]

theorem solves {a b i j : ℤ} (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) :
    step (solution a b) i j = source a i * source b j + source b i * source a j := by
  rw [← propagator hb hj,← propagator ha hj]
  unfold step solution
  ac_rfl

def Bounded (f : Plane) := ∃ m : ℤ, ∀ i j, m ≤ j → f i j = 0

/-- Two consecutive zero rows force the recurrence below them. -/
theorem unique {f g : Plane} (hf : Bounded f) (hg : Bounded g)
    (law : ∀ i j, 0 < j → step f i j = step g i j)
    (i j : ℤ) (hj : 0 ≤ j) : f i j = g i j := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  suffices h : ∀ k : ℕ, ∀ x y : ℤ, 0 ≤ y → max m n ≤ y+k → f x y = g x y from
    h (max m n - j).toNat i j hj (by omega)
  intro k
  induction k with
  | zero =>
    intro x y _ hy
    exact (hm x y (by omega)).trans (hn x y (by omega)).symm
  | succ k h =>
    intro x y hy e
    have eq := law x (y+1) (by omega)
    rw [step,step,add_sub_cancel_right,
      h x (y+1+1) (by omega) (by omega),
      h (x-1) (y+1) (by omega) (by omega),
      h (x+1) (y+1) (by omega) (by omega)] at eq
    exact add_right_cancel (add_right_cancel eq)

theorem resolve {a b : ℤ} {f : Plane}
    (ha : 0 < a) (hb : 0 < b) (hf : Bounded f)
    (law : ∀ i j, 0 < j → step f i j = source a i * source b j + source b i * source a j)
    (i j : ℤ) (hj : 0 ≤ j) : f i j = solution a b i j :=
  unique hf ⟨max a b,fun _ y h => by
      simp [solution,front,show ¬y < b by omega,show ¬y < a by omega]⟩
    (fun x y h => (law x y h).trans (solves ha hb h).symm) i j hj

end MathResearch.Skolem.Wave
