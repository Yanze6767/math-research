import MathResearch.Near.Frame

/-!
# Joining the blocks and their remaining positions
-/

namespace MathResearch.Near.Frame

open Site

abbrev Link := Site × Site

variable (t : Frame)

def exposed (r s : ℤ) : Set ℤ := {x | ∃ i, t.free i ∧ t.val r s i = x}

def length (e : Link) := Aff.diff (t.loc e.2) (t.loc e.1)
def supplies (l : List Link) (r s : ℤ) : Set ℤ := {d | ∃ e ∈ l, (t.length e).value r s = d}

abbrev clean (l : List Link) :=
  ∀ e ∈ l, t.free e.1 ∧ t.free e.2 ∧
    ∀ g ∈ l, (e.1 = g.1 → e = g) ∧ (e.2 = g.2 → e = g) ∧ e.1 ≠ g.2

def outO (r : ℤ) : Set ℤ := {i | i-t.α r ∈ span 4 r \ t.o.holes 4}
def outE (r s : ℤ) : Set ℤ :=
  {i | i-t.β r s ∈ span t.width (s-t.extra) \ t.e.holes t.width}

variable {t} {r s : ℤ}
variable {DO DE : Set ℤ} {l : List Link}

theorem Valid.close (v : t.Valid r s) (ok : t.clean l) :
    Pack (t.exposed r s) (t.supplies l r s) := by
  refine fromPairs (fun e => e ∈ l) (fun e : Link => t.val r s e.1) (fun e => t.val r s e.2)
    (fun e he => ?_) (fun e he g hg eq => ?_) (fun e he g hg eq => ?_)
    (fun e he g hg eq => ?_) ?_
  · exact ⟨⟨_,(ok _ he).1,rfl⟩,⟨_,(ok _ he).2.1,rfl⟩⟩
  · exact ((ok _ he).2.2 _ hg).1 (v.inj (ok _ he).1 (ok _ hg).1 eq)
  · exact ((ok _ he).2.2 _ hg).2.1 (v.inj (ok _ he).2.1 (ok _ hg).2.1 eq)
  · exact ((ok _ he).2.2 _ hg).2.2 (v.inj (ok _ he).1 (ok _ hg).2.1 eq)
  · rintro d ⟨e,he,rfl⟩
    exact ⟨e,he,(Aff.eval_diff _ _ _ _).symm⟩

theorem Valid.separate (v : t.Valid r s) (i : ℤ) (hi : i ∈ t.outO r ∪ t.outE r s) :
    i ∉ t.exposed r s := by
  rintro ⟨j,hj,rfl⟩
  have ex := t.outside r s v.rpos v.spos
  rcases hi with a|b
  · cases j with
    | O i =>
      apply a.2
      rw [valO,show t.α r+i-t.α r = i by omega]
      exact hj
    | E i => exact t.disjoint _ a.1 (v.ein hj)
    | X => exact ex.1 a.1
  · cases j with
    | E i =>
      apply b.2
      rw [valE,show t.β r s+i-t.β r s = i by omega]
      exact hj
    | O i => exact t.disjoint _ (v.oin hj) b.1
    | X => exact ex.2 b.1

theorem assemble (hr : 1 ≤ r) (hs : 1 ≤ s)
    (o : Strip 4 r (t.o.holes 4) DO)
    (e : Strip t.width (s-t.extra) (t.e.holes t.width) DE) (ok : t.clean l) :
    Pack (board (r+s+6)) ((DO ∪ DE) ∪ t.supplies l r s) := by
  have v : t.Valid r s := ⟨hr,hs,o.inside,e.inside⟩
  have u := o.fill.shift (t.α r) (Q := t.outO r) (by
    intro i hi
    simp only [outO,Set.mem_setOf_eq,show t.α r+i-t.α r = i by omega]
    exact hi)
  have w := e.fill.shift (t.β r s) (Q := t.outE r s) (by
    intro i hi
    simp only [outE,Set.mem_setOf_eq,show t.β r s+i-t.β r s = i by omega]
    exact hi)
  have z := u.join w (fun i h f => t.disjoint i h.1 f.1)
  apply ((z.join (v.close ok) v.separate).mono _ (Set.Subset.refl _))
  intro i hi
  apply t.interior r s i hr hs
  rcases hi with (a|b)|⟨j,hj,rfl⟩
  · exact Or.inl a.1
  · exact Or.inr (Or.inl b.1)
  · cases j with
    | O _ => exact Or.inl (v.oin hj)
    | E _ => exact Or.inr (Or.inl (v.ein hj))
    | X => exact Or.inr (Or.inr rfl)

end MathResearch.Near.Frame
