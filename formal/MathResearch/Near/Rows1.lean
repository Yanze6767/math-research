import MathResearch.Near.Rows

/-!
# Coverage of the construction by defect category
-/

namespace MathResearch.Near

open Site

set_option maxHeartbeats 500000 in
theorem row12 : works 1 2 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1, Aff.short 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : r%6 = 0 ∨
      r%6 = 2 ∨
      r%6 = 4 := by omega
  rcases cases with hcase|hcase|hcase
  · apply Scheme.run (M := []) (N := [r+2]) (u :=
      ⟨⟨.first, false, ⟨0, 0, false, 0⟩, ⟨0, 3, true, 0⟩⟩, ⟨1, 0, 2⟩,
      [(X, O 1), (O 2, E 2), (O 0, E 1), (O 3, E 5)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [r+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 3, true, 2⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 1, E 0), (O 3, E 3), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [r+2]) (u :=
      ⟨⟨.gap, true, ⟨0, 0, false, 0⟩, ⟨0, 3, true, 2⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 0, E 0), (O 1, E 3), (O 3, E 4), (E 1, E 5)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row13 : works 1 3 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1, Aff.short 3]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : r%4 = 3 ∨
      r%4 = 1 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := []) (N := [r+3]) (u :=
      ⟨⟨.first, false, ⟨0, 0, false, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 1, E 1), (O 3, E 4), (O 0, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 3, E 2), (O 0, E 0), (O 2, E 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row14 : works 1 4 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : b % 6 = 3 ∧ r%4 = 3 ∨
      b % 6 = 3 ∧ r%4 = 1 ∨
      4 ≤ r+1 ∧ b % 6 = 5 ∧ r%4 = 3 ∨
      b % 6 = 5 ∧ r%4 = 1 ∨
      4 ≤ r+1 ∧ b % 6 = 1 ∧ r%4 = 3 ∨
      b % 6 = 1 ∧ r%4 = 1 := by omega
  rcases cases with hcase|hcase|hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [b]) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 0⟩, ⟨0, 2, false, 0⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 2, E 1), (O 0, E 0), (O (-3), E (-2))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+3]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 0⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 0, E 0), (O 1, E 2), (O (-3), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+1]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 2⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 1⟩,
      [(O 3, X), (O 0, E (-1)), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+3]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 2⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 3, E 3), (O (-1), E 0), (O 0, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+1]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 1⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 3, E 3), (O 1, E 2), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [b]) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 1⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 3, E 2), (O 0, E 0), (O (-2), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row15 : works 1 5 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : r%6 = 2 ∧ b % 4 = 2 ∨
      4 ≤ r+1 ∧ r%6 = 4 ∧ b % 4 = 2 ∨
      r%6 = 2 ∧ b % 4 = 0 ∨
      4 ≤ r+1 ∧ r%6 = 0 ∧ b % 4 = 2 ∨
      4 ≤ r+1 ∧ r%6 = 0 ∧ b % 4 = 0 ∨
      r%6 = 4 ∧ b % 4 = 0 := by omega
  rcases cases with hcase|hcase|hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [r+3]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, true, 2⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 3, E 2), (O 4, E 4), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+1]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 2⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 2, E 2), (O 3, E 4), (O (-1), E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+3]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 2⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 3, E 3), (O (-1), E 0), (O 0, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+1]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 1⟩, ⟨0, 2, false, 0⟩⟩, ⟨1, 0, 1⟩,
      [(O 3, X), (O 1, E 0), (O (-2), E (-2)), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+1]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 1⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 3, E 3), (O 1, E 2), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+3]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 1⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 3, E 2), (O 0, E 0), (O (-2), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row16 : works 1 6 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1, Aff.top 0]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : s%4 = 2 ∨
      s%4 = 0 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [s+3]) (N := []) (u :=
      ⟨⟨.gap, false, ⟨0, 2, false, 1⟩, ⟨0, 0, false, 0⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 1, E 1), (O (-1), E 0), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+2]) (u :=
      ⟨⟨.last, false, ⟨0, 0, false, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(E 1, X), (O 1, E 2), (O 2, E 4), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row17 : works 1 7 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1, Aff.top 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+2 ∧ s%6 = 3 ∨
      s%4 = 1 ∨
      4 ≤ s+1 ∧ s%6 = 1 ∨
      4 ≤ s+1 ∧ s%6 = 5 := by omega
  rcases cases with hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [s+2]) (N := []) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 2⟩, ⟨0, 0, false, 0⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 3, E 2), (O (-1), E 0), (O 0, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 2, true, 1⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 1, E 0), (O 2, E 3), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+1]) (u :=
      ⟨⟨.last, false, ⟨0, 0, false, 0⟩, ⟨0, 3, true, 0⟩⟩, ⟨0, 1, 1⟩,
      [(E 2, X), (O 1, E 1), (O 3, E 5), (O 0, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+1]) (u :=
      ⟨⟨.last, false, ⟨0, 0, false, 0⟩, ⟨0, 3, true, 1⟩⟩, ⟨0, 1, 1⟩,
      [(E 2, X), (O 0, E 0), (O 2, E 4), (O 1, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row18 : works 1 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.short 1, Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+1 ∧ s%4 = 2 ∨
      4 ≤ s+1 ∧ s%4 = 0 ∨
      s%6 = 2 := by omega
  rcases cases with hcase|hcase|hcase
  · apply Scheme.run (M := [s+1]) (N := []) (u :=
      ⟨⟨.gap, false, ⟨0, 2, true, 0⟩, ⟨0, 0, false, 0⟩⟩, ⟨0, 1, 1⟩,
      [(X, E 0), (O 3, E 2), (O 1, E 1), (O 2, O 5)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [s+1]) (N := []) (u :=
      ⟨⟨.last, false, ⟨0, 2, false, 1⟩, ⟨0, 0, false, 0⟩⟩, ⟨0, 1, 1⟩,
      [(E 2, X), (O 1, E 1), (O (-1), E 0), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := []) (N := [s+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 3, false, 2⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 0, E (-1)), (O 2, E 2), (O 1, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

end MathResearch.Near
