import MathResearch.Near.Rows

/-!
# Coverage of the construction by defect category
-/

namespace MathResearch.Near

open Site

set_option maxHeartbeats 500000 in
theorem row44 : works 4 4 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone : List Aff := []
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
  have cases : 4 ≤ r+1 ∧ min a b % 6 = 5 ∧ r%4 = 3 ∨
      min a b % 6 = 1 ∧ r%4 = 1 ∨
      min a b % 6 = 3 ∧ r%4 = 3 ∨
      4 ≤ r+1 ∧ min a b % 6 = 3 ∧ r%4 = 1 ∨
      min a b % 6 = 5 ∧ r%4 = 1 ∨
      4 ≤ r+1 ∧ min a b % 6 = 1 ∧ r%4 = 3 := by omega
  rcases cases with hcase|hcase|hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [a, b]) (N := [r+1]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, true, 2⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 1⟩,
      [(O 3, X), (O 0, E (-1)), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, b]) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, true, 1⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 4, E 3), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, b]) (N := [r+3]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, true, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 5, E 4), (O 2, E 2), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, b]) (N := [r+1]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, false, 0⟩, ⟨0, 2, false, 0⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 1, E 1), (O (-1), E 0), (O (-4), E (-2))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, b]) (N := [r+3]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, false, 2⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O (-1), E (-1)), (O 1, E 2), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, b]) (N := [r+1]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, false, 1⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 2, E 2), (O (-1), E 0), (O (-3), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 1500000 in
theorem row45 : works 4 5 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone : List Aff := []
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
  have cases : a ≠ r+3 ∧ min a (r+3) % 6 = 3 ∧ b % 4 = 0 ∨
      4 ≤ r-1 ∧ a ≠ r-1 ∧ min a (r-1) % 6 = 5 ∧ b % 4 = 2 ∨
      a ≠ r+5 ∧ min a (r+5) % 6 = 5 ∧ b % 4 = 2 ∨
      a ≠ r+3 ∧ min a (r+3) % 6 = 5 ∧ b % 4 = 2 ∨
      4 ≤ r+1 ∧ a ≠ r+1 ∧ min a (r+1) % 6 = 5 ∧ b % 4 = 0 ∨
      a ≠ r+3 ∧ min a (r+3) % 6 = 1 ∧ b % 4 = 2 ∨
      a ≠ r+3 ∧ min a (r+3) % 6 = 1 ∧ b % 4 = 0 ∨
      a ≠ r+3 ∧ min a (r+3) % 6 = 3 ∧ b % 4 = 2 ∨
      4 ≤ r+1 ∧ a ≠ r+1 ∧ min a (r+1) % 6 = 5 ∧ b % 4 = 2 ∨
      a ≠ r+3 ∧ min a (r+3) % 6 = 5 ∧ b % 4 = 0 ∨
      a ≠ r+5 ∧ min a (r+5) % 6 = 5 ∧ b % 4 = 0 ∨
      4 ≤ r+1 ∧ a ≠ r+1 ∧ min a (r+1) % 6 = 1 ∧ b % 4 = 0 := by
    have V : b%4 = 0 ∨ b%4 = 2 := by omega
    by_cases e : a = r+3
    · -- The bridge cannot repeat the omitted odd length. Shift it by 2 or 4.
      subst a
      have e1 : min (r+3) (r-1) = r-1 := by omega
      rcases V with v|v <;> simp [v,e1] <;> omega
    · -- The bridge has length r+3. Only the two displayed residues matter.
      have U : min a (r+3)%6 = 1 ∨ min a (r+3)%6 = 3 ∨ min a (r+3)%6 = 5 := by omega
      rcases U with u|u|u <;> rcases V with v|v <;> simp [e,u,v]
  rcases cases with hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [a, r+3]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨1, 3, false, 0⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 3, E 3), (O 1, E 2), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r-1]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨1, 3, true, 2⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, -1⟩,
      [(O 5, X), (O 2, E 1), (O 4, E 4), (O 1, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+5]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨1, 3, false, 2⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 5⟩,
      [(X, O 4), (O 1, E 1), (O 3, E 4), (O 0, E 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+3]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, false, 2⟩, ⟨0, 2, false, 0⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 2, E 1), (O (-2), E (-2)), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+1]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, true, 2⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 1⟩,
      [(O 3, X), (O 0, E (-1)), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+3]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, false, 1⟩, ⟨0, 2, false, 0⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O 0, E 0), (O (-3), E (-2)), (O (-1), E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+3]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, true, 1⟩, ⟨0, 2, true, 1⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 4, E 3), (O 2, E 2), (O (-1), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+3]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, true, 0⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 3⟩,
      [(O 1, X), (O 5, E 4), (O 2, E 2), (O 0, E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+1]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, true, 2⟩, ⟨0, 2, true, 0⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 2, E 2), (O 3, E 4), (O (-1), E 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+3]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, false, 2⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 3⟩,
      [(X, O 2), (O (-1), E (-1)), (O 1, E 2), (O (-2), E 0)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+5]) (N := [b]) (u :=
      ⟨⟨.gap, false, ⟨-1, 3, false, 2⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 5⟩,
      [(O (-1), X), (O 1, E 0), (O 2, E 2), (O (-2), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a, r+1]) (N := [b]) (u :=
      ⟨⟨.first, false, ⟨-1, 3, false, 1⟩, ⟨0, 2, false, 1⟩⟩, ⟨1, 0, 1⟩,
      [(X, O 0), (O 2, E 2), (O (-1), E 0), (O (-3), E (-1))]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row46 : works 4 6 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 0]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : s%6 = 0 ∨
      s%6 = 2 ∨
      4 ≤ s ∧ s%6 = 4 := by omega
  rcases cases with hcase|hcase|hcase
  · apply Scheme.run (M := [a]) (N := [s+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 3, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 2, E 2), (O 4, E 5), (O 1, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a]) (N := [s+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 3, false, 2⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O (-1), E (-1)), (O 1, E 2), (O 0, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a]) (N := [s]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 3, false, 2⟩⟩, ⟨0, 1, 0⟩,
      [(X, E (-1)), (O 2, E 2), (O 0, E 1), (O (-1), O 1)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row47 : works 4 7 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 1]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : 4 ≤ s+1 ∧ s%6 = 1 ∨
      s%6 = 3 ∨
      4 ≤ s+1 ∧ s%6 = 5 ∨
      a % 6 = 5 := by omega
  rcases cases with hcase|hcase|hcase|hcase
  · apply Scheme.run (M := [a]) (N := [s+1]) (u :=
      ⟨⟨.last, false, ⟨0, 1, true, 0⟩, ⟨0, 3, true, 0⟩⟩, ⟨0, 1, 1⟩,
      [(E 2, X), (O 1, E 1), (O 3, E 5), (O 2, O 4)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a]) (N := [s+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, true, 0⟩, ⟨0, 3, true, 1⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 1, E 0), (O 3, E 4), (O 2, O 4)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a]) (N := [s+1]) (u :=
      ⟨⟨.gap, false, ⟨0, 1, false, 0⟩, ⟨0, 3, false, 1⟩⟩, ⟨0, 1, 1⟩,
      [(X, E 0), (O (-1), E (-2)), (O 1, E 2), (O 0, O 2)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a]) (N := [s+3]) (u :=
      ⟨⟨.gap, false, ⟨0, 3, true, 2⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 3⟩,
      [(X, E 2), (O 4, E 3), (O 0, E 1), (O 1, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

set_option maxHeartbeats 500000 in
theorem row48 : works 4 8 := by
  intro r s a b hr hs he ha hb hab hpar
  simp [kind] at ha hb
  let gone := [Aff.top 2]
  have h : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b := by
    simp [gone]
    omega
  have cases : a % 4 = 3 ∨
      a % 4 = 1 := by omega
  rcases cases with hcase|hcase
  · apply Scheme.run (M := [a]) (N := [s+2]) (u :=
      ⟨⟨.last, false, ⟨0, 2, true, 0⟩, ⟨0, 1, true, 0⟩⟩, ⟨0, 1, 2⟩,
      [(E 1, X), (O 3, E 3), (O 1, E 2), (O 2, O 5)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega
  · apply Scheme.run (M := [a]) (N := [s+2]) (u :=
      ⟨⟨.gap, false, ⟨0, 2, false, 1⟩, ⟨0, 1, false, 0⟩⟩, ⟨0, 1, 2⟩,
      [(X, E 1), (O 1, E 0), (O (-1), E (-1)), (O 0, O 3)]⟩) hr hs he
      (by unfold gone; decide +kernel) h
    simp [Scheme.valid, Scheme.removed, Tip.fits, Frame.width, Frame.extra, mem_band, Aff.value]
    omega

end MathResearch.Near
