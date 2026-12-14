import MathResearch.Near.Recipe

/-!
# Odd and even blocks with one extra position
-/

namespace MathResearch.Near

/-- Affine offsets a*r+b*s+c in the two block sizes. -/
structure Aff where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

namespace Aff

def value (z : Aff) (r s : ℤ) := z.a*r+z.b*s+z.c
def diff (z w : Aff) : Aff := ⟨z.a-w.a,z.b-w.b,z.c-w.c⟩

theorem eval_diff (z w : Aff) (r s : ℤ) :
    (diff z w).value r s = z.value r s - w.value r s := by
  simp only [value,diff,Int.sub_mul]
  omega

def short (d : ℤ) : Aff := ⟨0,0,d⟩
def top (i : ℤ) : Aff := ⟨1,1,4+i⟩

@[simp] theorem short_val (d r s : ℤ) : (short d).value r s = d := by simp [value,short]
@[simp] theorem top_val (i r s : ℤ) : (top i).value r s = r+s+4+i := by
  simp only [top,value,Int.one_mul]
  omega

end Aff

inductive Gate where
  | first | gap | last
  deriving DecidableEq, Repr

inductive Site where
  | O (i : ℤ) | E (i : ℤ) | X
  deriving DecidableEq, Repr

/-- With widen = true, release distance 4 from the even block. -/
structure Frame where
  gate : Gate
  widen : Bool
  o : Tip
  e : Tip
  deriving Repr

def board (n : ℤ) := within 0 (2*n-5)
def want (n a b : ℤ) : Set ℤ := {d | 1 ≤ d ∧ d ≤ n ∧ d ≠ a ∧ d ≠ b}

namespace Frame

open Site Gate

variable (t : Frame)

def extra : ℤ := if t.widen then 1 else 0
def width := 3+2*t.extra
def firstO : ℤ := if t.gate = first then 1 else 0
def firstE : ℤ := (if t.gate = last then 4 else 5)-t.extra

def loc : Site → Aff
  | O i => ⟨1,0,t.firstO+i⟩
  | E i => ⟨2,1,t.firstE+i⟩
  | X => match t.gate with
    | first => ⟨0,0,0⟩
    | gap => ⟨2,0,4⟩
    | last => ⟨2,2,7⟩

def free : Site → Prop
  | O i => i ∈ t.o.holes 4
  | E i => i ∈ t.e.holes t.width
  | X => True

instance decFree (i : Site) : Decidable (t.free i) := by
  cases i <;> simp only [free,Tip.holes]
  · split <;> simp only [mem_within,Set.mem_setOf_eq,vacant,gaps] <;> infer_instance
  · split <;> simp only [mem_within,Set.mem_setOf_eq,vacant,gaps] <;> infer_instance
  · infer_instance

def val (r s : ℤ) (i : Site) := (t.loc i).value r s
def α (r : ℤ) := r+t.firstO
def β (r s : ℤ) := 2*r+s+t.firstE

@[simp] theorem valO (r s i : ℤ) : t.val r s (O i) = t.α r+i := by
  simp only [val,loc,Aff.value,α,Int.one_mul,Int.zero_mul]
  omega

@[simp] theorem valE (r s i : ℤ) : t.val r s (E i) = t.β r s+i := by
  simp only [val,loc,Aff.value,β,Int.one_mul]
  omega

def Osite (r : ℤ) (i : ℤ) := i-t.α r ∈ span 4 r
def Esite (r s : ℤ) (i : ℤ) := i-t.β r s ∈ span t.width (s-t.extra)

variable {r s : ℤ}

theorem disjoint (i : ℤ) (u : t.Osite r i) (v : t.Esite r s i) : False := by
  cases t with
  | mk g w o e =>
    cases g <;> simp [Osite,Esite,α,β,width,mem_span,firstE,firstO] at u v <;> omega

theorem interior (r s i : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h : t.Osite r i ∨ t.Esite r s i ∨ i = t.val r s X) :
    i ∈ board (r+s+6) := by
  cases t with
  | mk g w o e =>
    cases g <;>
      simp [Osite,Esite,α,β,width,mem_span,firstE,firstO,val,loc,Aff.value,board] at h ⊢ <;>
      omega

theorem outside (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬t.Osite r (t.val r s X) ∧ ¬t.Esite r s (t.val r s X) := by
  cases t with
  | mk g w o e =>
    cases g <;>
      simp [Osite,Esite,α,β,width,mem_span,firstE,firstO,val,loc,Aff.value] <;> omega

structure Valid (r s : ℤ) : Prop where
  rpos : 1 ≤ r
  spos : 1 ≤ s
  odd : t.o.holes 4 ⊆ span 4 r
  even : t.e.holes t.width ⊆ span t.width (s-t.extra)

variable {t}

theorem Valid.oin (v : t.Valid r s) {i : ℤ} (h : t.free (O i)) :
    t.Osite r (t.val r s (O i)) := by
  unfold Osite
  rw [valO,show t.α r+i-t.α r = i by omega]
  exact v.odd h

theorem Valid.ein (v : t.Valid r s) {i : ℤ} (h : t.free (E i)) :
    t.Esite r s (t.val r s (E i)) := by
  unfold Esite
  rw [valE,show t.β r s+i-t.β r s = i by omega]
  exact v.even h

theorem Valid.inj (v : t.Valid r s) {i j : Site} (u : t.free i) (w : t.free j)
    (eq : t.val r s i = t.val r s j) : i = j := by
  have ex := t.outside r s v.rpos v.spos
  cases i <;> cases j
  · simp only [valO] at eq
    congr 1
    omega
  · exact (t.disjoint _ (v.oin u) (eq.symm ▸ v.ein w)).elim
  · exact (ex.1 (eq ▸ v.oin u)).elim
  · exact (t.disjoint _ (v.oin w) (eq ▸ v.ein u)).elim
  · simp only [valE] at eq
    congr 1
    omega
  · exact (ex.2 (eq ▸ v.ein u)).elim
  · exact (ex.1 (eq.symm ▸ v.oin w)).elim
  · exact (ex.2 (eq.symm ▸ v.ein w)).elim
  · rfl

end Frame

end MathResearch.Near
