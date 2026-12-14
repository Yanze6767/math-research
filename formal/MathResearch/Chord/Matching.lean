import MathResearch.Chord.Families

/-!
# Structure of the crossing graph

Two independent edges and any fifth letter would give genus three.
If all edges meet and there is no triangle, an edge supplies a
two-coloring. In the nonbipartite case all edges must belong to a
single triangle.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n : ℕ} {w : Diagram n}

def Meeting (w : Diagram n) : Prop :=
  ∀ x y u v, w.Cross x y → w.Cross u v → u = x ∨ u = y ∨ v = x ∨ v = y

theorem Two.meeting (h : w.Two 1 2) (ne : n ≠ 4) : w.Meeting := by
  intro x y u v xy uv
  by_contra! apart
  obtain ⟨ux,uy,vx,vy⟩ := apart
  have size : ({v,u,x,y} : Finset (Fin n)).card = 4 := by
    simp [ux, uy, vx, vy, (crossed_ne uv).symm, crossed_ne xy]
  have ge := card_le_card (subset_univ ({v,u,x,y} : Finset (Fin n)))
  rw [size, card_univ, Fintype.card_fin] at ge
  obtain ⟨z, hz⟩ := unused {v,u,x,y} (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hz
  obtain ⟨zv,zu,zx,zy⟩ := hz
  obtain ⟨s, high⟩ := force_three xy uv ux uy vx vy zx zy zu zv
  have := (h.2 _).mp (show w.Attains (w.genus s) from ⟨s,rfl⟩)
  omega

theorem Meeting.triangle (h : w.Meeting) (nb : ¬ w.Bipartite) :
    ∃ x y z, w.Triangle x y z := by
  have edge : ∃ x y, w.Cross x y := by
    by_contra none
    exact nb ⟨fun _ => false, fun i j c => False.elim (none ⟨i,j,c⟩)⟩
  obtain ⟨x, y, xy⟩ := edge
  by_contra no
  let color := fun i => decide (w.Cross y i)
  have yes (i) (c : w.Cross y i) : color i = true := decide_eq_true c
  have neg (i) (c : w.Cross x i) : color i = false :=
    decide_eq_false fun d => no ⟨x,y,i,xy,c,d⟩
  have x1 := yes _ (cross_rev xy)
  have y0 := neg _ xy
  apply nb
  refine ⟨color, ?_⟩
  intro i j c eq
  rcases h x y i j xy c with e | e | e | e
  · subst i; simp [x1, neg j c] at eq
  · subst i; simp [y0, yes j c] at eq
  · subst j; simp [x1, neg i (cross_rev c)] at eq
  · subst j; simp [y0, yes i (cross_rev c)] at eq

theorem Meeting.isolated (h : w.Meeting) {x y z : Fin n} (tri : w.Triangle x y z)
    (i : Fin n) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) (j : Fin n) : ¬w.Cross i j := by
  intro c
  obtain ⟨xy,xz,yz⟩ := tri
  have a := h x y i j xy c
  have b := h x z i j xz c
  have d := h y z i j yz c
  have e := crossed_ne xy
  have f := crossed_ne xz
  have g := crossed_ne yz
  grind

theorem Two.triangular (h : w.Two 1 2) (ne : n ≠ 4) : w.Triangular := by
  have nb : ¬ w.Bipartite := by
    intro b
    have := (h.2 0).mp (w.planar.mpr b)
    omega
  have meet := h.meeting ne
  obtain ⟨x,y,z,tri⟩ := meet.triangle nb
  exact ⟨h.no_separation,x,y,z,tri, fun i ix iy iz =>
    adjacent_of_isolated h.no_separation (meet.isolated tri i ix iy iz)⟩

theorem triangular_iff (w : Diagram n) (ne : n ≠ 4) : w.Two 1 2 ↔ w.Triangular :=
  ⟨fun h => h.triangular ne, fun h => h.range⟩

end MathResearch.Chord.Diagram
