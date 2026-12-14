import MathResearch.Rigid.Form

/-!
# Reconstruction of the two boundary colors

Given the initial forward color and a candidate kernel vector,
walk along the transverse circuit. The last obstruction to a valid
coloring is exactly the action of the bordered matrix.
-/

namespace MathResearch.Rigid.Form

open Chord Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Disk ι) (s : Mask ι)

def extra (y : ι → Bit) (k : ℕ) := ∑ i, before (D.L i) k * y i

omit [DecidableEq ι] in
theorem extra_left (y : ι → Bit) (i : ι) :
    extra D y (D.L i + 1) = extra D y (D.L i) + y i := by
  classical
  let z := D.L i
  have e (j : ι) : before (D.L j) (z+1) * y j =
      before (D.L j) z * y j + if j = i then y i else 0 := by
    by_cases h : j = i
    · subst j; simp [z,before]
    · simp [Disk.before_same (show D.L j ≠ z from D.different h _ _),h]
  change (∑ j, before (D.L j) (z+1) * y j) = (∑ j, before (D.L j) z * y j) + y i
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]

omit [DecidableEq ι] in
theorem extra_right (y : ι → Bit) (i : ι) :
    extra D y (D.R i + 1) = extra D y (D.R i) := by
  have ne (j : ι) : D.L j ≠ D.R i := fun h => Bool.false_ne_true (D.distinct _ _ _ _ h).2
  simp only [extra,Disk.before_same (ne _)]

theorem extra_diff (y : ι → Bit) (i : ι) :
    extra D y (D.L i) + extra D y (D.R i) = spread D y i + y i := by
  have e (j : ι) : before (D.L j) (D.L i) * y j + before (D.L j) (D.R i) * y j =
      mark D i j * y j + if j = i then y i else 0 := by
    have h : before (D.L j) (D.L i) + before (D.L j) (D.R i) =
        mark D i j + if j = i then 1 else 0 := by
      by_cases b : j = i
      · subst j
        unfold mark
        rw [if_pos rfl, add_assoc, ← before_pair (D.ends i).symm, twice_left]
      · have a := before_pair (show D.L i ≠ D.L j from D.different (Ne.symm b) _ _)
        have c := before_pair (show D.R i ≠ D.L j from D.different (Ne.symm b) _ _)
        unfold mark
        rw [if_neg b,add_zero]
        have u : before (D.L j) (D.L i) = before (D.L i) (D.L j) + 1 := by
          rw [← a,twice_left]
        have v : before (D.L j) (D.R i) = before (D.R i) (D.L j) + 1 := by
          rw [← c,twice_left]
        rw [u,v,add_add_add_comm,twice,add_zero]
    rw [← add_mul,h,add_mul]
    by_cases b : j = i <;> simp [b]
  unfold extra spread
  rw [← sum_add_distrib]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]

def forward (a : Bit) (z : Vector ι) (k : ℕ) :=
  D.walk a (jump D s z) k + extra D (eval D.matrix (tailBits z)) k

@[simp] theorem forward_zero (a : Bit) (z : Vector ι) : forward D s a z 0 = a := by
  simp [forward,extra,before]

theorem forward_end (a : Bit) (z : Vector ι) :
    forward D s a z D.slots = a + action D s z none := by
  have l (i : ι) : before (D.L i) D.slots = 1 := if_pos (D.bounds i false)
  simp [forward,Disk.walk_end,extra,l,action]

theorem forward_free (a : Bit) (z : Vector ι) {k : ℕ} (h : Free D k) :
    forward D s a z (k+1) = forward D s a z k := by
  simp only [forward,D.walk_straight _ _ h,extra,Disk.L,Disk.before_same (h _ false)]

theorem forward_first (a : Bit) (z : Vector ι) (i : ι) :
    forward D s a z (D.L i+1) = forward D s a z (D.L i) +
      (diff D z (D.R i) + bit (s i) * tailBits z i) := by
  have exp : jump D s z i + eval D.matrix (tailBits z) i =
      diff D z (D.R i) + bit (s i) * tailBits z i := by
    have h := D.walk_difference (z none) (tailBits z) i
    unfold jump diff
    rw [Disk.L, D.walk_step]
    unfold Disk.L at h
    rw [add_right_comm, add_assoc (D.walk _ _ _), add_comm (tailBits z i), ← h, twice_left]
  unfold forward
  rw [extra_left,Disk.L,D.walk_step,add_add_add_comm,exp]

theorem forward_second (a : Bit) (z : Vector ι) (i : ι) :
    forward D s a z (D.R i+1) = forward D s a z (D.R i) +
      (diff D z (D.L i+1) + bit (s i) * tailBits z i) := by
  unfold forward
  rw [extra_right,Disk.R,D.walk_step,add_right_comm]
  rfl

private theorem at_vertex : ∀ l r t x y u v : Bit, l + r = y + x →
    ((u + (l + x + t * x)) + (v + y) = r + t * (l + r) ↔ u + v + t * y = 0) := by
  decide +kernel

theorem forward_match (a : Bit) (z : Vector ι) (i : ι) :
    forward D s a z (D.L i) + forward D s a z (D.R i) =
      diff D z (D.R i) + bit (s i) * (diff D z (D.L i) + diff D z (D.R i)) ↔
      action D s z (some i) = 0 := by
  have r : jump D s z i = diff D z (D.L i) + tailBits z i + bit (s i) * tailBits z i := by
    unfold jump diff
    rw [Disk.L,D.walk_step]
  unfold forward
  rw [add_add_add_comm, D.walk_difference,extra_diff,r]
  exact at_vertex _ _ _ _ _ _ _ (D.walk_difference _ _ i)

def rebuild (a : Bit) (z : Vector ι) : Trace :=
  fun k => (forward D s a z k, forward D s a z k + diff D z k)

theorem side_rebuild (a : Bit) (z : Vector ι) :
    side (rebuild D s a z) = diff D z := by
  funext k
  exact twice_left _ _

theorem change_rebuild (a : Bit) (z : Vector ι) :
    change D (rebuild D s a z) = tailBits z := by
  rw [change,side_rebuild]
  exact D.change_walk _ _

theorem rebuild_valid (a : Bit) (z : Vector ι) :
    Valid D s (rebuild D s a z) ↔ action D s z = 0 := by
  constructor
  · intro v
    funext i
    cases i with
    | none =>
      have e : forward D s a z D.slots = forward D s a z 0 := congrArg Prod.fst v.close
      rw [forward_end,forward_zero] at e
      exact add_left_cancel (e.trans (add_zero a).symm)
    | some i =>
      have e := (v.bits i).2.2.2
      rw [side_rebuild] at e
      exact (forward_match _ _ _ _ i).mp e
  · intro h
    constructor
    · intro i
      have e : action D s z (some i) = 0 := congrFun h _
      apply (turn_bits _ _ _ _ _).mpr
      have color (k : ℕ) : mix (rebuild D s a z k) = diff D z k :=
        congrFun (side_rebuild _ _ _ _) k
      have ft (k : ℕ) : (rebuild D s a z k).1 = forward D s a z k := rfl
      have first : diff D z (D.L i) + diff D z (D.L i+1) = tailBits z i :=
        congrFun (D.change_walk (z none) (tailBits z)) i
      simp only [color,ft,first]
      exact ⟨D.walk_step _ _ _ true,forward_first _ _ _ _ _,forward_second _ _ _ _ _,
        (forward_match _ _ _ _ _).mpr e⟩
    · intro k free
      simp only [rebuild,forward_free _ _ _ _ free,diff,D.walk_straight _ _ free]
    · simp [rebuild,diff,forward_end,h,Disk.walk_end]

end MathResearch.Rigid.Form
