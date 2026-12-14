import MathResearch.Chord.Entries

/-!
# Planarity

A mixed band or a same-side crossing pair gives a linked pair in the
disk. Conversely a coloring of the crossing graph by two sides gives
a zero matrix.
-/

namespace MathResearch.Chord

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Mat ι}

theorem handles_of_zero (h : ∀ i j, M i j = 0) : handles M = 0 := by
  have z (v : ι → Bit) : eval M v = 0 := by funext i; simp [eval, h]
  have e : outputs M = {0} := by
    ext f
    simp [mem_outputs, z, eq_comm]
  simp [handles, rank, e]

theorem card_to_handles {d : ℕ} (h : 2^(2*d) ≤ (outputs M).card) : d ≤ handles M := by
  have le : 2 * d ≤ rank M := by
    simpa [Nat.log_pow (by decide : 1 < 2), rank] using Nat.log_mono_right (b := 2) h
  unfold handles
  omega

theorem handles_upper {d : ℕ} (h : (outputs M).card < 2^(2*(d+1))) : handles M ≤ d := by
  have lt : rank M < 2 * (d+1) := Nat.log_lt_of_lt_pow (output_pos M).ne' h
  unfold handles
  omega

namespace Diagram

variable {n : ℕ} {w : Diagram n} {s : Choice n}

def Bipartite (w : Diagram n) : Prop :=
  ∃ color : Fin n → Bool, ∀ i j, w.Cross i j → color i ≠ color j

theorem linked {i j : Option (Fin n)} (e : w.mat s i j = 1) : 1 ≤ w.genus s := by
  rw [genus_eq]
  apply card_to_handles
  exact pair_lower (w.diag _ _) (w.diag _ _) e ((w.symmetry _ _ _).trans e)

theorem planar (w : Diagram n) : w.Attains 0 ↔ w.Bipartite := by
  constructor
  · rintro ⟨s, h⟩
    have same (i) : s i false = s i true := by
      by_contra bad
      have := linked (show w.mat s none (some i) = 1 by simp [w.base, bad])
      omega
    have pure (i) : ∀ t, s i t = s i false := by
      intro t; cases t; rfl; exact (same i).symm
    refine ⟨fun i => s i false, ?_⟩
    intro i j cross eq
    have link : w.mat s (some i) (some j) = 1 := by
      rw [entry_pure cross _ _ (pure i) (pure j), if_pos eq]
    have := linked link
    omega
  · rintro ⟨c, proper⟩
    let s : Choice n := fun i _ => c i
    refine ⟨s, ?_⟩
    have base0 (x) : w.mat s none x = 0 := by
      cases x
      · exact w.diag _ _
      · simp [w.base, s]
    rw [genus_eq]
    apply handles_of_zero
    rintro (_ | i) (_ | j)
    · exact base0 _
    · exact base0 _
    · exact (w.symmetry _ _ _).trans (base0 _)
    by_cases e : i = j
    · subst j; exact w.diag _ _
    rcases w.arrangement e with a | a | a | a
    · exact entry_apart s a
    · rw [entry_nested s a, mixedBit_eq, if_pos rfl]
    · rw [w.symmetry, entry_nested s a, mixedBit_eq, if_pos rfl]
    · exact (entry_pure (s := s) a (c i) (c j) (fun _ => rfl) (fun _ => rfl)).trans
        (if_neg (proper i j a))

theorem triangle_positive {x y z : Fin n} (xy : w.Cross x y) (xz : w.Cross x z)
    (yz : w.Cross y z) (s : Choice n) : 1 ≤ w.genus s := by
  by_contra lt
  obtain ⟨c, h⟩ := w.planar.mp ⟨s, by omega⟩
  have a := h x y xy
  have b := h x z xz
  have d := h y z yz
  cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all

theorem small_upper (w : Diagram n) (s : Choice n) : w.genus s ≤ (n + 1) / 2 := by
  unfold genus Disk.genus
  rw [Fintype.card_option, Fintype.card_fin, (w.disk s).cohn_lempel]
  omega

end Diagram

end MathResearch.Chord
