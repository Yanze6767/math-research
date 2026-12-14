import MathResearch.Chord.Shape

/-!
# Genus ranges of the two standard families

The upper bounds use the two-vector description on every row outside
the triangle. A mixed attachment gives genus one. The lower endpoint
and the remaining value are certified by the crossing tests.
-/

namespace MathResearch.Chord.Diagram

open Finset

variable {n : ℕ} {w : Diagram n}

/-- There is always an unused label outside a set of fewer than n labels. -/
theorem unused (S : Finset (Fin n)) (small : S.card < n) : ∃ i, i ∉ S := by
  by_contra! full
  have h : (univ : Finset (Fin n)) ⊆ S := fun i _ => full i
  have := card_le_card h
  rw [card_univ, Fintype.card_fin] at this
  omega

theorem Paired.upper (h : w.Paired) (s : Choice n) : w.genus s ≤ 1 := by
  have bound := pair_upper (M := w.mat s) (mixedVector s) w.second
    (fun i => isolated_row s h.simple i (fun j _ => h j))
  rw [genus_eq]
  exact handles_upper (by omega)

theorem Paired.range (h : w.Paired) (hn : 0 < n) : w.Two 0 1 := by
  refine ⟨by decide, ?_⟩
  intro g
  constructor
  · rintro ⟨s,rfl⟩
    have := h.upper s
    omega
  · rintro (rfl | rfl)
    · exact w.planar.mpr ⟨fun _ => false, fun i j c => False.elim ((h i).isolated j c)⟩
    · exact ⟨w.mixed, w.mixed_genus hn h.simple⟩

theorem Two.paired (h : w.Two 0 1) (hn : n ≠ 2) : w.Paired := by
  intro i
  apply adjacent_of_isolated h.no_separation
  intro j cross
  have ne := crossed_ne cross
  have two : ({i, j} : Finset (Fin n)).card = 2 := by simp [ne]
  have n2 := card_le_card (subset_univ ({i,j} : Finset (Fin n)))
  rw [two, card_univ, Fintype.card_fin] at n2
  obtain ⟨z, hz⟩ := unused {i,j} (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hz
  obtain ⟨s, large⟩ := force_two cross hz.1 hz.2
  have := (h.2 _).mp (show w.Attains (w.genus s) from ⟨_, rfl⟩)
  omega

theorem paired_iff (w : Diagram n) (hn : 0 < n) (ne : n ≠ 2) :
    w.Two 0 1 ↔ w.Paired := ⟨fun h => h.paired ne, fun h => h.range hn⟩

theorem Triangular.upper (h : w.Triangular) (s : Choice n) : w.genus s ≤ 2 := by
  obtain ⟨no, x, y, z, _, rest⟩ := h
  let E : Finset (Option (Fin n)) := {some x, some y, some z}
  have small : E.card ≤ 3 := Finset.card_le_three
  have applyRow (p : Option (Fin n)) (hp : p ∉ E) (i : Fin n) (e : p = some i) :
      w.Adjacent i := by
    subst p
    simp [E] at hp
    exact rest i hp.1 hp.2.1 hp.2.2
  have bound := rows_upper (M := w.mat s) (mixedVector s) w.second E
    (fun i hi => isolated_row s no i (applyRow i hi))
  have le : 2 ^ E.card ≤ (2 : ℕ)^3 := Nat.pow_le_pow_right (by decide) small
  rw [genus_eq]
  apply handles_upper
  omega

theorem Triangular.range (h : w.Triangular) : w.Two 1 2 := by
  obtain ⟨x,y,z,⟨xy,xz,yz⟩,_⟩ := h.2
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  refine ⟨by decide, ?_⟩
  intro g
  constructor
  · rintro ⟨s,rfl⟩
    have a := triangle_positive xy xz yz s
    have b := h.upper s
    omega
  · rintro (rfl | rfl)
    · exact ⟨w.mixed, w.mixed_genus hn h.1⟩
    · obtain ⟨s,low⟩ := force_two xy (crossed_ne xz).symm (crossed_ne yz).symm
      exact ⟨s,le_antisymm (h.upper s) low⟩

/-- Conjecture 3.4 cannot hold below three chords. -/
theorem no_small (w : Diagram n) (hn : n < 3) : ¬ w.Two 1 2 := by
  intro h
  obtain ⟨s,e⟩ := h.witnesses.2
  have := w.small_upper s
  omega

end MathResearch.Chord.Diagram
