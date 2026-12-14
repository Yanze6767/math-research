import MathResearch.Chord.Planar

/-!
# Crossing tests

A crossing pair on the inner circle contributes two independent bits.
An additional crossing pair on the outer circle contributes another two.
A mixed band and the cut band contribute the last two. We certify these
lower bounds by recovering the input bits from just the displayed rows.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n : ℕ} {w : Diagram n} {x y z u v : Fin n}

/-- One crossing and a third chord force genus at least two. -/
theorem force_two (xy : w.Cross x y) (zx : z ≠ x) (zy : z ≠ y) :
    ∃ s, 2 ≤ w.genus s := by
  let s : Choice n := fun i a => if i = z then a else false
  let M := w.mat s
  have bx : M none (some x) = 0 := by simp [M, w.base, s, Ne.symm zx]
  have by' : M none (some y) = 0 := by simp [M, w.base, s, Ne.symm zy]
  have bz : M none (some z) = 1 := by simp [M, w.base, s]
  have link : M (some x) (some y) = 1 := by
    exact (entry_pure (s := s) xy false false (by simp [s, Ne.symm zx])
      (by simp [s, Ne.symm zy])).trans (if_pos rfl)
  have xb := (w.symmetry s (some x) none).trans bx
  have yb := (w.symmetry s (some y) none).trans by'
  have zb := (w.symmetry s (some z) none).trans bz
  have yx := (w.symmetry s (some y) (some x)).trans link
  let F : (Bit × Bit × Bit × Bit) → (Option (Fin n) → Bit) := fun p =>
    eval M (point none p.1 + point (some x) p.2.1 +
      point (some y) p.2.2.1 + point (some z) p.2.2.2)
  have inj : Function.Injective F := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    have hd : d = h := by simpa [F, eval_add, bx, by', bz, M] using congrFun eq none
    subst h
    have hc : c = g := by simpa [F, eval_add, xb, link, M] using congrFun eq (some x)
    have hb : b = f := by simpa [F, eval_add, yb, yx, M] using congrFun eq (some y)
    subst g f
    have ha : a = e := by simpa [F, eval_add, zb, M] using congrFun eq (some z)
    exact ha ▸ rfl
  have incl : Set.MapsTo F ↑(univ : Finset (Bit × Bit × Bit × Bit)) ↑(outputs M) :=
    fun _ _ => eval_mem M _
  refine ⟨s, ?_⟩
  rw [genus_eq]
  apply card_to_handles
  simpa [M, Fintype.card_prod, Bit, ZMod.card] using card_le_card_of_injOn _ incl inj.injOn

/-- Two crossings on four distinct chords and a fifth chord force
genus at least three. -/
theorem force_three (xy : w.Cross x y) (uv : w.Cross u v)
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y)
    (zx : z ≠ x) (zy : z ≠ y) (zu : z ≠ u) (zv : z ≠ v) :
    ∃ s, 3 ≤ w.genus s := by
  let s : Choice n := fun i a => if i = z then a else decide (i = u ∨ i = v)
  let M := w.mat s
  have sx : ∀ a, s x a = false := by simp [s, Ne.symm zx, Ne.symm ux, Ne.symm vx]
  have sy : ∀ a, s y a = false := by simp [s, Ne.symm zy, Ne.symm uy, Ne.symm vy]
  have su : ∀ a, s u a = true := by simp [s, Ne.symm zu]
  have sv : ∀ a, s v a = true := by simp [s, Ne.symm zv]
  have bx : M none (some x) = 0 := by simp [M, w.base, sx]
  have by' : M none (some y) = 0 := by simp [M, w.base, sy]
  have bu : M none (some u) = 0 := by simp [M, w.base, su]
  have bv : M none (some v) = 0 := by simp [M, w.base, sv]
  have bz : M none (some z) = 1 := by simp [M, w.base, s]
  have xy1 : M (some x) (some y) = 1 :=
    (entry_pure xy false false sx sy).trans (if_pos rfl)
  have uv1 : M (some u) (some v) = 1 :=
    (entry_pure uv true true su sv).trans (if_pos rfl)
  have xu : M (some x) (some u) = 0 := inner_outer ux.symm (sx _) (sx _) (su _) (su _)
  have xv : M (some x) (some v) = 0 := inner_outer vx.symm (sx _) (sx _) (sv _) (sv _)
  have yu : M (some y) (some u) = 0 := inner_outer uy.symm (sy _) (sy _) (su _) (su _)
  have yv : M (some y) (some v) = 0 := inner_outer vy.symm (sy _) (sy _) (sv _) (sv _)
  have xb := (w.symmetry s (some x) none).trans bx
  have yb := (w.symmetry s (some y) none).trans by'
  have ub := (w.symmetry s (some u) none).trans bu
  have vb := (w.symmetry s (some v) none).trans bv
  have zb := (w.symmetry s (some z) none).trans bz
  have yx := (w.symmetry s (some y) (some x)).trans xy1
  have vu := (w.symmetry s (some v) (some u)).trans uv1
  let F : (Bit × Bit × Bit × Bit × Bit × Bit) → (Option (Fin n) → Bit) := fun p =>
    eval M (point none p.1 + point (some x) p.2.1 + point (some y) p.2.2.1 +
      point (some u) p.2.2.2.1 + point (some v) p.2.2.2.2.1 + point (some z) p.2.2.2.2.2)
  have inj : Function.Injective F := by
    rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩ eq
    have hf : f = l := by
      simpa [F, eval_add, bx, by', bu, bv, bz, M] using congrFun eq none
    subst l
    have hc : c = i := by
      simpa [F, eval_add, xb, xy1, xu, xv, M] using congrFun eq (some x)
    have hb : b = h := by
      simpa [F, eval_add, yb, yx, yu, yv, M] using congrFun eq (some y)
    subst i h
    have he : e = k := by simpa [F, eval_add, ub, uv1, M] using congrFun eq (some u)
    have hd : d = j := by simpa [F, eval_add, vb, vu, M] using congrFun eq (some v)
    subst k j
    have ha : a = g := by simpa [F, eval_add, zb, M] using congrFun eq (some z)
    exact ha ▸ rfl
  have incl : Set.MapsTo F ↑(univ : Finset (Bit × Bit × Bit × Bit × Bit × Bit)) ↑(outputs M) :=
    fun _ _ => eval_mem M _
  refine ⟨s, ?_⟩
  rw [genus_eq]
  apply card_to_handles
  simpa [M, Fintype.card_prod, Bit, ZMod.card] using card_le_card_of_injOn _ incl inj.injOn

end MathResearch.Chord.Diagram
