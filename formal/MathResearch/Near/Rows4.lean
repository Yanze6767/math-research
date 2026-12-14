import MathResearch.Near.Rows

/-!
# Coverage of the construction by defect category
-/

namespace MathResearch.Near

open Site

set_option maxHeartbeats 500000 in
theorem row55 : works 5 5 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone : List Aff := []
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
  have cases : 4 ≤ r+2 ∧ r%6 = 1 ∧ min a b % 4 = 2 ∨
      4 ≤ r+2 ∧ r%6 = 3 ∧ min a b % 4 = 2 ∨
      r%6 = 1 ∧ min a b % 4 = 0 ∨
      4 ≤ r+2 ∧ r%6 = 3 ∧ min a b % 4 = 0 ∨
      4 ≤ r+2 ∧ r%6 = 5 ∧ min a b % 4 = 0 ∨
      4 ≤ r+2 ∧ r%6 = 5 ∧ min a b % 4 = 2 := by omega
  rcases cases with hcase|hcase|hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [r+2]) (N := [a, b]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 0⟩, ⟨1, 2, false, 0⟩⟩, ⟨1, 0, 2⟩,
      [(X, O 1), (O 2, E 2), (O 0, E 1), (O (-3), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+2]) (N := [a, b]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 2⟩, ⟨1, 2, false, 0⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 3, E 2), (O (-1), E (-1)), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+4]) (N := [a, b]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 2⟩, ⟨1, 2, false, 1⟩⟩, ⟨1, 0, 4⟩,
      [(O 0, X), (O 2, E 1), (O 3, E 3), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+2]) (N := [a, b]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, false, 2⟩, ⟨-1, 2, true, 1⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 3, E 2), (O (-1), E (-1)), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+2]) (N := [a, b]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 1⟩, ⟨1, 2, false, 1⟩⟩, ⟨1, 0, 2⟩,
      [(X, O 1), (O 3, E 3), (O 0, E 1), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [r+2]) (N := [a, b]) (u :=
      ⟨⟨.first, false, ⟨0, 3, false, 1⟩, ⟨-1, 2, true, 0⟩⟩, ⟨1, 0, 2⟩,
      [(X, O 1), (O 3, E 3), (O 0, E 1), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row56 : works 5 6 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 0]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+2 ∧ a % 4 = 2 ∨
      a % 4 = 0 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [s+2]) (N := [a]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 2, E 2), (O 3, E 4), (O 1, O 4)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [s+4]) (N := [a]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 2, true, 1⟩⟩, ⟨0, 1, 4⟩,
      [(X, E 3), (O 0, E 0), (O 1, E 2), (O (-1), O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row57 : works 5 7 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : a % 4 = 2 ∨
      4 ≤ s+1 ∧ a % 4 = 0 ∨
      s%6 = 2 := by omega
  rcases cases with hcase|hcase|hcase
  · apply Scheme.run (M := [s+3]) (N := [a]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 2, E 1), (O 3, E 4), (O 1, O 4)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [s+1]) (N := [a]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 2, false, 1⟩⟩, ⟨0, 1, 1⟩,
      [(X, E 0), (O 0, E (-1)), (O 1, E 2), (O (-1), O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [s+3]) (N := [a]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, true, 2⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 4, E 3), (O 0, E 1), (O 1, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row58 : works 5 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+2 ∧ a % 4 = 2 ∨
      a % 4 = 0 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [s+2]) (N := [a]) (u :=
      ⟨⟨.last, false, ⟨0, 1, true, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(E 1, X), (O 2, E 2), (O 3, E 4), (O 1, O 4)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [s+4]) (N := [a]) (u :=
      ⟨⟨.last, false, ⟨0, 1, false, 0⟩, ⟨0, 2, false, 1⟩⟩, ⟨0, 1, 4⟩,
      [(E (-1), X), (O 0, E 0), (O 1, E 2), (O (-1), O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row67 : works 6 7 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 0, Aff.top 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [r+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 1, E 2), (E 1, E 3), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

set_option maxHeartbeats 500000 in
theorem row68 : works 6 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 0, Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 2, E 2), (E 1, E 3), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

set_option maxHeartbeats 500000 in
theorem row78 : works 7 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 1, Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  apply Scheme.run (M := []) (N := [r+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 0, false, 0⟩, ⟨0, 1, false, 0⟩⟩, ⟨1, 0, 2⟩,
      [(O 2, X), (O 1, E 0), (E (-1), E 1), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
  simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
  omega

end MathResearch.Near
