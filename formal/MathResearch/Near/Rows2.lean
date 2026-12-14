import MathResearch.Near.Rows

/-!
# Coverage of the construction by defect category
-/

namespace MathResearch.Near

open Site

set_option maxHeartbeats 500000 in
theorem row23 : works 2 3 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 2, Aff.short 3]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := [r+3]) (N := []) (u :=
      ⟨⟨.first, false, ⟨0, 1, false, 0⟩, ⟨0, 0, false, 0⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 0, E 0), (O 1, E 2), (O (-1), E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

set_option maxHeartbeats 500000 in
theorem row24 : works 2 4 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : r%6 = 0 ∨
      r%6 = 2 ∨
      r%6 = 4 := by omega
  rcases cases with hcase|hcase|hcase
  · apply Scheme.run (M := [b]) (N := [r+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 3, true, 0⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 3, E 2), (O 1, E 1), (O 4, E 5)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+2]) (u :=
      ⟨⟨.first, false, ⟨0, 1, false, 0⟩, ⟨0, 3, true, 2⟩⟩, ⟨1, 0, 2⟩,
      [(X, O 1), (O 0, E 0), (O 2, E 3), (O (-1), E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 3, false, 1⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O (-1), E (-2)), (O 0, E 0), (O 1, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row25 : works 2 5 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ r+2 ∧ b % 6 = 2 ∨
      b % 6 = 4 ∨
      4 ≤ r+2 ∧ b % 6 = 0 ∨
      b ≠ r+3 ∧ min b (r+3) % 6 = 4 := by omega
  rcases cases with hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [r+2]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 3, true, 0⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 3, E 2), (O 1, E 1), (O 4, E 5)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+4]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 3, false, 2⟩⟩, ⟨1, 0, 4⟩,
      [(O 0, X), (O 2, E 1), (O (-1), E (-1)), (O 1, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+2]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 3, false, 1⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O (-1), E (-2)), (O 0, E 0), (O 1, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [b, r+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨1, 3, false, 2⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 3, E 2), (O 0, E 0), (O 2, E 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row26 : works 2 6 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 2, Aff.top 0]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [s+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 1, E 1), (O 2, E 3), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

set_option maxHeartbeats 500000 in
theorem row27 : works 2 7 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 2, Aff.top 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [s+2]) (u :=
      ⟨⟨.last, false, ⟨0, 0, false, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(E 1, X), (O 2, E 2), (O 1, E 3), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

set_option maxHeartbeats 500000 in
theorem row28 : works 2 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 2, Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+2 ∨
      s%6 = 1 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [s+2]) (N := []) (u :=
      ⟨⟨.last, false, ⟨0, 1, false, 0⟩, ⟨0, 0, false, 0⟩⟩, ⟨0, 1, 2⟩,
      [(E 1, X), (O 0, E 0), (O 1, E 2), (O (-1), O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 3, false, 2⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 0, E (-1)), (O 1, E 1), (O 2, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row34 : works 3 4 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 3]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ r+1 ∧ r%4 = 3 ∨
      r%4 = 1 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [b]) (N := [r+1]) (u :=
      ⟨⟨.first, false, ⟨0, 1, false, 0⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 2, E 2), (O (-1), E 0), (O 1, E 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 0, E (-1)), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row35 : works 3 5 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 3]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ r+1 ∧ b % 4 = 2 ∨
      b % 4 = 0 ∨
      b ≠ r+2 ∧ min b (r+2) % 4 = 0 := by omega
  rcases cases with hcase|hcase|hcase
  · apply Scheme.run (M := [r+1]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 1⟩,
      [(O 3, X), (O 2, E 1), (O 4, E 4), (O 1, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+3]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 0, E (-1)), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [b, r+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨1, 2, false, 1⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 1, E 0), (O 3, E 3), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row36 : works 3 6 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 3, Aff.top 0]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [s+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 3, E 3), (O 1, E 2), (O 0, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

set_option maxHeartbeats 500000 in
theorem row37 : works 3 7 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 3, Aff.top 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+2 ∧ s%4 = 3 ∨
      s%4 = 1 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [s+2]) (N := []) (u :=
      ⟨⟨.gap, false, ⟨0, 2, false, 1⟩, ⟨0, 0, false, 0⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 3, E 2), (O (-1), E 0), (O 0, O 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+3]) (u :=
      ⟨⟨.last, false, ⟨0, 0, false, 0⟩, ⟨0, 2, true, 1⟩⟩, ⟨0, 1, 3⟩,
      [(E 0, X), (O 3, E 3), (O 0, E 2), (O 1, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row38 : works 3 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 3, Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [s+2]) (u :=
      ⟨⟨.last, false, ⟨0, 0, false, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(E 1, X), (O 3, E 3), (O 1, E 2), (O 0, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

end MathResearch.Near
