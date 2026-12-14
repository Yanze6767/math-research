import MathResearch.Langford.Plan

/-!
# Three exact partitions of an infinite parameter family
-/

namespace MathResearch.Langford

namespace Lin

def cycle (p : Lin) : Lin := ⟨p.c,p.v,p.w,p.u⟩
def flip (p : Lin) : Lin := ⟨p.c,p.u,p.w,p.v⟩

def zero (p : Lin) : Lin := ⟨p.c,0,p.v,p.w⟩
def succ (p : Lin) : Lin := ⟨p.c+p.u,p.u,p.v,p.w⟩
def even (p : Lin) : Lin := ⟨p.c,p.u+p.u,p.v,p.w⟩
def odd (p : Lin) : Lin := ⟨p.c+p.u,p.u+p.u,p.v,p.w⟩
def geq (p : Lin) : Lin := ⟨p.c,p.u,p.u+p.v,p.w⟩
def lt (p : Lin) : Lin := ⟨p.c+p.v,p.u+p.v,p.v,p.w⟩

end Lin

namespace Family

def change (f : Family) (g : Lin → Lin) : Family := ⟨g f.a,g f.n,g f.r⟩

def Realizes (f : Family) (i j k : ℕ) : Prop :=
  ∀ a n r : ℕ, f.a.atN i j k = a → f.n.atN i j k = n → f.r.atN i j k = r → place a n r

variable {f : Family} {g : Lin → Lin} {i j k : ℕ}

theorem use_at (h : (f.change g).works) (x y z : ℕ)
    (e : ∀ p, (g p).atN x y z = p.atN i j k) : f.Realizes i j k := by
  intro a n r ha hn hr
  exact h x y z a n r ((e f.a).trans ha) ((e f.n).trans hn) ((e f.r).trans hr)

theorem undo_cycle (h : (f.change Lin.cycle).works) : f.works := by
  intro i j k
  apply use_at h j k i
  intro p
  simp only [Lin.atN,Lin.cycle]
  omega

theorem undo_flip (h : (f.change Lin.flip).works) : f.works := by
  intro i j k
  apply use_at h i k j
  intro p
  simp only [Lin.atN,Lin.flip]
  omega

theorem peel (a : (f.change Lin.zero).works) (b : (f.change Lin.succ).works) :
    f.works := by
  intro i j k
  cases i with
  | zero =>
    apply use_at a 0 j k
    intro p
    simp [Lin.atN,Lin.zero]
  | succ i =>
    apply use_at b i j k
    intro p
    simp only [Lin.atN,Lin.succ,Nat.cast_add,Nat.cast_succ,Int.mul_add,Int.mul_one]
    omega

theorem double (a : (f.change Lin.even).works) (b : (f.change Lin.odd).works) :
    f.works := by
  intro i j k
  by_cases hi : i%2 = 0
  · let u := i/2
    have hi' : i = u+u := by unfold u; omega
    rw [hi']
    apply use_at a u j k
    intro p
    simp only [Lin.atN,Lin.even,Nat.cast_add,Int.add_mul,Int.mul_add]
  · let u := i/2
    have hi' : i = u+u+1 := by unfold u; omega
    rw [hi']
    apply use_at b u j k
    intro p
    simp only [Lin.atN,Lin.odd,Nat.cast_add,Nat.cast_one,Int.mul_add,Int.add_mul,Int.mul_one]
    omega

theorem compare (a : (f.change Lin.geq).works) (b : (f.change Lin.lt).works) :
    f.works := by
  intro i j k
  by_cases e : j ≤ i
  · let x := i-j
    have h : i = x+j := by unfold x; omega
    rw [h]
    apply use_at a x j k
    intro p
    simp only [Lin.atN,Lin.geq,Nat.cast_add,Int.add_mul,Int.mul_add]
    omega
  · let y := j-i-1
    have h : j = i+y+1 := by unfold y; omega
    rw [h]
    apply use_at b i y k
    intro p
    simp only [Lin.atN,Lin.lt,Nat.cast_add,Nat.cast_one,Int.add_mul,Int.mul_add,Int.mul_one]
    omega

/-- Bring the selected coordinate to the front. A comparison can use
either of the other two coordinates as its second argument. -/
def rotate (f : Family) (q : ℕ) : Family :=
  match q%3 with
  | 0 => f
  | 1 => f.change Lin.cycle
  | _ => (f.change Lin.cycle).change Lin.cycle

def select (f : Family) (q : ℕ) : Family :=
  if q < 9 then f.rotate q else (f.rotate q).change Lin.flip

def low (f : Family) (q : ℕ) :=
  (f.select q).change (if q < 3 then Lin.zero else if q < 6 then Lin.even else Lin.geq)

def high (f : Family) (q : ℕ) :=
  (f.select q).change (if q < 3 then Lin.succ else if q < 6 then Lin.odd else Lin.lt)

theorem split_ok {q : ℕ} (a : (f.low q).works) (b : (f.high q).works) : f.works := by
  have h : (f.select q).works := by
    unfold low at a
    unfold high at b
    split at a <;> rename_i h <;> simp only [h,if_true,if_false] at b
    · exact peel a b
    · split at a <;> rename_i h' <;> simp only [h',if_true,if_false] at b
      · exact double a b
      · exact compare a b
  have w : (f.rotate q).works := by
    unfold select at h
    split at h
    · exact h
    · exact undo_flip h
  unfold rotate at w
  split at w
  · exact w
  · exact undo_cycle w
  · exact undo_cycle (undo_cycle w)

end Family

inductive Tree
  | leaf (p : Plan)
  | branch (q : ℕ) (l r : Tree)

def Tree.check : Tree → Family → Bool
  | .leaf p, f => f.accepts p
  | .branch q l r, f => l.check (f.low q) && r.check (f.high q)

theorem verified (t : Tree) {f : Family} (h : t.check f = true) : f.works := by
  induction t generalizing f with
  | leaf p => exact accepted h
  | branch q l r ihl ihr =>
    rw [Tree.check,Bool.and_eq_true] at h
    exact Family.split_ok (q := q) (ihl h.1) (ihr h.2)

end MathResearch.Langford
