import MathResearch.Insertion.Slots

/-!
# Arredondo's Question 1, Chapter 6, pp. 42–43 (2014)
-/

namespace MathResearch.Nesting.Word

open Finset
variable {n k j : ℕ} {w : Word n} {g : Gaps n}

/-- A gap pair is covered if one optimal timing of the original word
    admits a level satisfying the inequalities and the two triple tests. -/
def Covered (w : Word n) (k : ℕ) (g : Gaps n) : Prop :=
  ∃ X b t, w.Optimal k X b t ∧ ∃ c, w.Slot g X b t c

/-- The literal property of Question 1. -/
def Stable (w : Word n) (k : ℕ) : Prop :=
  ∀ (g : Gaps n) j, (w.augment g).HasIndex j → j ≤ k

theorem insertion_bounds (hw : w.HasIndex k) (hv : (w.augment g).HasIndex j) :
    k ≤ j ∧ j ≤ k+1 := by
  constructor
  · obtain ⟨Y,b,s,⟨hs,he⟩⟩ := hv.optimal
    have hle := hw.lower hs.remove
    by_cases hy : 0 ∈ Y
    · have hcard := card_new (withoutNew Y)
      rw [restore_with hy] at hcard
      omega
    · have hcard := card_map (s := withoutNew Y) (Fin.succEmb n)
      rw [restore_without hy] at hcard
      omega
  · have := hv.2 _ ((w.augment g).pad ((w.augment_restrict g).lift hw.1) (subset_univ _))
    simp only [card_univ, card_map, Fintype.card_fin] at this
    omega

theorem covered_iff (hw : w.HasIndex k) (hv : (w.augment g).HasIndex j) :
    w.Covered k g ↔ j = k := by
  have hle := (insertion_bounds hw hv).1
  constructor
  · rintro ⟨X,b,t,⟨ht,he⟩,c,hc⟩
    have hbound := hv.lower (hc.extend ht)
    rw [card_new] at hbound
    omega
  · rintro rfl
    obtain ⟨Y,b,s,⟨hs,he⟩⟩ := hv.optimal
    have hbound := hw.lower hs.remove
    have hy : 0 ∈ Y := by
      by_contra hh
      have hcard := card_map (s := withoutNew Y) (Fin.succEmb n)
      rw [restore_without hh] at hcard
      omega
    have hcard := card_new (withoutNew Y)
    rw [restore_with hy] at hcard
    exact ⟨_,_,_,⟨hs.remove,by omega⟩,_,hs.slot hy⟩

theorem uncovered_iff (hw : w.HasIndex k) (hv : (w.augment g).HasIndex j) :
    ¬w.Covered k g ↔ j = k+1 := by
  have := insertion_bounds hw hv
  rw [covered_iff hw hv]
  omega

/-- A characterization entirely in terms of the original optimal timings. -/
theorem question_one (hw : w.HasIndex k) : w.Stable k ↔ ∀ g, w.Covered k g := by
  constructor
  · intro h g
    obtain ⟨i,hi⟩ := (w.augment g).has_index
    exact (covered_iff hw hi).mpr (Nat.le_antisymm (h g i hi) (insertion_bounds hw hi).1)
  · intro h g i hi
    exact ((covered_iff hw hi).mp (h g)).le

end MathResearch.Nesting.Word
