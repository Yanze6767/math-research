import MathResearch.Langford.Words

/-!
# Nonnegative affine widths for three free parameters
-/

namespace MathResearch.Langford

/-- An affine function evaluated at three arbitrary natural numbers. -/
structure Lin where
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  deriving DecidableEq, Repr

namespace Lin

def add (x y : Lin) : Lin := ⟨x.c+y.c,x.u+y.u,x.v+y.v,x.w+y.w⟩
def num (n : ℕ) : Lin := ⟨n,0,0,0⟩
def double (x : Lin) := add x x

/-- Evaluate in the integers so that endpoints can also be used in Near.Pack. -/
def atN (p : Lin) (i j k : ℕ) : ℤ :=
  (p.c:ℤ) + p.u*i + p.v*j + p.w*k

variable (i j k : ℕ)

@[simp] theorem at_num (n : ℕ) : (num n).atN i j k = n := by simp [atN,num]

@[simp] theorem at_add (x y : Lin) :
    (add x y).atN i j k = x.atN i j k + y.atN i j k := by
  simp only [atN,add,Nat.cast_add,Int.add_mul]
  omega

@[simp] theorem at_double (x : Lin) :
    x.double.atN i j k = 2*x.atN i j k := by
  rw [double,at_add,two_mul]

theorem nonneg (x : Lin) : 0 ≤ x.atN i j k := by
  unfold atN
  positivity

def constantParity (x : Lin) : Bool := x.u%2 == 0 && x.v%2 == 0 && x.w%2 == 0

theorem fixed {x : Lin} (h : x.constantParity = true) :
    x.atN i j k % 2 = (x.c:ℤ)%2 := by
  simp only [constantParity,Bool.and_eq_true,beq_iff_eq] at h
  have hl {z : ℕ} (hz : z%2 = 0) (t : ℕ) : (z:ℤ)*t%2 = 0 := by
    rw [Int.mul_emod,show (z:ℤ)%2 = 0 by omega]
    simp
  have hu := hl h.1.1 i
  have hv := hl h.1.2 j
  have hw := hl h.2 k
  unfold atN
  omega

end Lin

structure Family where
  a : Lin
  n : Lin
  r : Lin
  deriving Repr

def Family.works (f : Family) : Prop :=
  ∀ i j k a n r : ℕ, f.a.atN i j k = a → f.n.atN i j k = n → f.r.atN i j k = r →
    place a n r

end MathResearch.Langford
