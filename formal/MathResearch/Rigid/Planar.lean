import MathResearch.Rigid.Change

/-!
# Planar masks

A planar rotation forces every vertex of the interlacement graph
to have even degree. Two planar masks differ by a constant on each
component. Compare Simon (arXiv:2310.08806v4), Proposition 1.11,
Corollary 1.13 and Theorem 1.14.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Disk ι} {s t : Mask ι}

theorem even_degree (h : Gives D s 0) (i : ι) : eval D.matrix 1 i = 0 := by
  obtain ⟨f,v,_,d,x⟩ := realize h 0 1 0
  have sides : ∀ k, side f k = 1 := by
    intro k
    rw [← v.recover, d, x]
    simp [Disk.walk]
  have forward (k : ℕ) : D.walk (f 0).1 1 k = (f k).1 := by
    induction k with
    | zero => exact D.walk_zero _ _
    | succ k ih =>
      by_cases free : ∀ i j, D.pos i j ≠ k
      · rw [D.walk_straight _ _ free, ih, v.straight k free]
      · push_neg at free
        obtain ⟨j,b,rfl⟩ := free
        rw [D.walk_step, ih]
        cases b
        · rw [(v.bits j).2.1]; simp [sides,x]
        · rw [(v.bits j).2.2.1]; simp [sides,x]
  have eq := D.walk_difference (f 0).1 1 i
  rw [forward, forward, (v.bits i).2.2.2, sides, sides] at eq
  simpa using (show eval D.matrix 1 i + 1 = 0 + 1 by simpa using eq.symm)

def shift (s t : Mask ι) (x : ι → Bit) (j : ι) : Bit :=
  bit (s j) * x j + bit (t j) * x j

omit [DecidableEq ι] in
theorem same_changes {f g : Trace} (v : Valid D s f) (w : Valid D t g)
    (sd : side f = side g) (cx : change D f = change D g) (k : ℕ) :
    D.walk ((f 0).1 + (g 0).1) (shift s t (change D f)) k = (f k).1 + (g k).1 := by
  induction k with
  | zero => exact D.walk_zero _ _
  | succ k ih =>
    by_cases free : ∀ i j, D.pos i j ≠ k
    · rw [D.walk_straight _ _ free, ih, v.straight k free, w.straight k free]
    · push_neg at free
      obtain ⟨i,b,rfl⟩ := free
      rw [D.walk_step, ih]
      cases b
      · rw [(v.bits i).2.1,(w.bits i).2.1,add_add_add_comm (f (D.L i)).1
          (side f (D.R i) + _), add_add_add_comm (side f (D.R i)), sd, cx]
        simp [shift]
      · rw [(v.bits i).2.2.1,(w.bits i).2.2.1,add_add_add_comm (f (D.R i)).1
          (side f (D.L i + 1) + _), add_add_add_comm (side f (D.L i + 1)), sd, cx]
        simp [shift]

theorem mask_equation (h : Gives D s 0) (k : Gives D t 0) (x : ι → Bit) (i : ι) :
    eval D.matrix (shift s t x) i = (bit (s i) + bit (t i)) * eval D.matrix x i := by
  obtain ⟨f,v,_,d,cx⟩ := realize h 0 0 x
  obtain ⟨g,w,_,e,cy⟩ := realize k 0 0 x
  have sd : side f = side g := by rw [← v.recover, ← w.recover, d,e,cx,cy]
  have sy := same_changes v w sd (cx.trans cy.symm)
  have dif := D.walk_difference (side g 0) (change D g) i
  rw [w.recover,cy] at dif
  have eq := D.walk_difference ((f 0).1+(g 0).1) (shift s t (change D f)) i
  rw [sy,sy,add_add_add_comm,(v.bits i).2.2.2,(w.bits i).2.2.2, sd,
    add_add_add_comm (side g (D.R i)),twice,zero_add, ← add_mul, dif, cx, mul_add] at eq
  apply add_right_cancel (b := shift s t x i)
  rw [← eq,shift,add_mul (bit (s i)) (bit (t i)) (x i)]

theorem along_edge (h : Gives D s 0) (k : Gives D t 0) {i j : ι}
    (edge : D.matrix i j ≠ 0) : bit (s i) + bit (t i) = bit (s j) + bit (t j) := by
  have eq := mask_equation h k (point j 1) i
  have pt : shift s t (point j 1) = point j (bit (s j) + bit (t j)) := by
    funext r
    by_cases e : r = j <;> simp [shift,point,e]
  rw [pt,eval_point,eval_point,mul_one,mul_comm (D.matrix i j)] at eq
  exact mul_right_cancel₀ edge eq.symm

/-- Change the forward and backward colors by the same amount. -/
def translate (f : Trace) (y : ℕ → Bit) : Trace :=
  fun k => ((f k).1 + y k, (f k).2 + y k)

theorem side_translate (f : Trace) (y : ℕ → Bit) : side (translate f y) = side f := by
  funext k
  simp only [side, translate, mix]
  rw [add_add_add_comm, twice, add_zero]

omit [DecidableEq ι] in
theorem change_translate (D : Disk ι) (f : Trace) (y : ℕ → Bit) :
    change D (translate f y) = change D f := by
  rw [change,side_translate]; rfl

theorem translate_valid {f : Trace} (v : Valid D s f)
    (eq : ∀ i, eval D.matrix (shift s t (change D f)) i =
      (bit (s i) + bit (t i)) * eval D.matrix (change D f) i) :
    Valid D t (translate f (D.walk 0 (shift s t (change D f)))) := by
  let y := shift s t (change D f)
  constructor
  · intro i
    apply (turn_bits _ _ _ _ _).mpr
    have cv (k : ℕ) : mix (translate f (D.walk 0 y) k) = side f k :=
      congrFun (side_translate _ _) k
    have step (k : ℕ) : (translate f (D.walk 0 y) k).1 =
        (f k).1 + D.walk 0 y k := rfl
    change side (translate f (D.walk 0 y)) (D.R i+1) = _ ∧ _
    simp only [side_translate, show shift s t (change D f) = y from rfl, cv, step]
    obtain ⟨hd,h1,h2,h3⟩ := v.bits i
    have bitEq : bit (s i) * change D f i + y i = bit (t i) * change D f i := twice_left _ _
    have val : side f (D.L i) + side f (D.L i+1) = change D f i := rfl
    rw [val]
    refine ⟨hd, ?_, ?_, ?_⟩
    · rw [h1, Disk.L,D.walk_step, add_add_add_comm (f _).1 _ (D.walk _ _ _),
        add_assoc (side f _), bitEq]
    · rw [h2, Disk.R,D.walk_step, add_add_add_comm (f _).1 _ (D.walk _ _ _),
        add_assoc (side f _), bitEq]
    · have diff := D.walk_difference (side f 0) (change D f) i
      rw [v.recover] at diff
      rw [add_add_add_comm,h3,D.walk_difference, diff, eq, add_mul, add_assoc (side f _),
        mul_add, mul_add, add_assoc _ _ (y i), add_add_add_comm
          (bit (s i) * eval _ _ _) (bit (s i) * change _ _ _), twice, zero_add,
        add_left_comm (bit (s i) * change _ _ _), bitEq]
  · intro k free
    simp [translate,v.straight k free,D.walk_straight _ _ free]
  · simp [translate,v.close,D.walk_end]

/-- Difference masks are constant along all edges, and this suffices. -/
theorem planar_coset (h : Gives D s 0) (t : Mask ι) :
    Gives D t 0 ↔ ∀ i j, D.matrix i j ≠ 0 →
      bit (s i) + bit (t i) = bit (s j) + bit (t j) := by
  refine ⟨fun k _ _ e => along_edge h k e, ?_⟩
  intro agree
  apply (planar_iff D t).mpr
  rintro ⟨a,d,x⟩
  obtain ⟨f,v,hf,hd,hx⟩ := realize h a d x
  have eq (i : ι) : eval D.matrix (shift s t (change D f)) i =
      (bit (s i) + bit (t i)) * eval D.matrix (change D f) i := by
    unfold eval
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j _
    by_cases e : D.matrix i j = 0
    · simp [e]
    · rw [agree i j e, shift, ← add_mul, mul_left_comm]
  refine ⟨⟨_,translate_valid v eq⟩,?_⟩
  simp only [encode,side_translate,change_translate,hd,hx]
  simp [translate,hf]

/-- If there is any edge in the planar case, the vertex has a
second neighbor. -/
theorem another (h : Gives D s 0) {i j : ι} (edge : D.matrix i j ≠ 0) :
    ∃ k, k ≠ j ∧ D.matrix i k ≠ 0 := by
  by_contra! only
  have eq : eval D.matrix 1 i = D.matrix i j := by
    unfold eval
    rw [sum_eq_single j]
    · simp
    · intro k _ e; simp [only k e]
    · simp
  exact edge (eq.symm.trans (even_degree h i))

end MathResearch.Rigid
