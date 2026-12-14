import MathResearch.Chord.Triangle

/-!
# The exceptional sizes

Every two-chord diagram has range {0,1}. A four-chord diagram has range
{1,2} precisely when three of its chords cross pairwise.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n : ℕ} {w : Diagram n}

/-- A short range precludes a separated triple even before uniqueness
is known. -/
private theorem small_simple (max : ∀ s, w.genus s ≤ 1) : ¬w.Separated := by
  intro sep
  obtain ⟨g, _, _, s, e⟩ := three_of_separated sep
  have := max s
  omega

theorem every_two (w : Diagram 2) : w.Two 0 1 := by
  have max (s) : w.genus s ≤ 1 := w.small_upper s
  have bp : w.Bipartite := by
    refine ⟨fun i => decide (i.val = 0), ?_⟩
    intro i j h
    have ne := crossed_ne h
    have d : i.val ≠ j.val := fun e => ne (Fin.ext e)
    by_cases e : i.val = 0
    · simp [e, show j.val ≠ 0 by omega]
    · simp [e, show j.val = 0 by omega]
  refine ⟨by decide, ?_⟩
  intro g
  constructor
  · rintro ⟨s,rfl⟩
    have := max s
    omega
  · rintro (rfl|rfl)
    · exact w.planar.mpr bp
    · exact ⟨_, w.mixed_genus (by decide) (small_simple max)⟩

private theorem two_parts {x y u v : Fin n} (all : ∀ i, i=x ∨ i=y ∨ i=u ∨ i=v)
    (a : ¬w.Cross x y) (b : ¬w.Cross u v) : w.Bipartite := by
  refine ⟨fun i => decide (i=x ∨ i=y), ?_⟩
  intro i j c
  have ne := crossed_ne c
  have opposite := cross_rev c
  have ai := all i
  have aj := all j
  simp only [ne_eq, decide_eq_decide]
  grind

theorem four_triangle {w : Diagram 4} (nb : ¬w.Bipartite) : ∃ x y z, w.Triangle x y z := by
  by_cases meet : w.Meeting
  · exact meet.triangle nb
  unfold Meeting at meet
  push_neg at meet
  obtain ⟨x,y,u,v,xy,uv,ux,uy,vx,vy⟩ := meet
  have eq : ({v,u,x,y} : Finset (Fin 4)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [ux,uy,vx,vy,(crossed_ne uv).symm,crossed_ne xy]
  have all (i : Fin 4) : i = v ∨ i = u ∨ i = x ∨ i = y := by
    have mem : i ∈ ({v,u,x,y} : Finset (Fin 4)) := eq.symm ▸ mem_univ i
    simpa using mem
  by_contra none
  apply nb
  by_cases c : w.Cross x u ∨ w.Cross y v
  · have nxv : ¬w.Cross x v := by
      intro xv
      rcases c with xu | yv
      · exact none ⟨x,u,v,xu,xv,uv⟩
      · exact none ⟨x,y,v,xy,xv,yv⟩
    have nyu : ¬w.Cross y u := by
      intro yu
      rcases c with xu | yv
      · exact none ⟨x,y,u,xy,xu,yu⟩
      · exact none ⟨y,u,v,yu,yv,uv⟩
    exact two_parts (fun i => by have := all i; tauto) nxv nyu
  · exact two_parts (fun i => by have := all i; tauto) (x := x) (y := u) (u := y) (v := v)
      (fun h => c (Or.inl h)) (fun h => c (Or.inr h))

theorem four_iff (w : Diagram 4) : w.Two 1 2 ↔ ∃ x y z, w.Triangle x y z := by
  constructor
  · intro h
    apply four_triangle
    intro bp
    have := (h.2 0).mp (w.planar.mpr bp)
    omega
  · rintro ⟨x,y,z,xy,xz,yz⟩
    have low := triangle_positive xy xz yz
    have high (s) : w.genus s ≤ 2 := w.small_upper s
    have no : ¬w.Separated := by
      intro sep
      obtain ⟨g, ⟨s,e⟩, _, t,f⟩ := three_of_separated sep
      have := low s
      have := high t
      omega
    refine ⟨by decide, ?_⟩
    intro g
    constructor
    · rintro ⟨s,rfl⟩
      have := low s
      have := high s
      omega
    · rintro (rfl|rfl)
      · exact ⟨_,w.mixed_genus (by decide) no⟩
      · obtain ⟨s,h⟩ := force_two xy (crossed_ne xz).symm (crossed_ne yz).symm
        exact ⟨s,le_antisymm (high s) h⟩

end MathResearch.Chord.Diagram
