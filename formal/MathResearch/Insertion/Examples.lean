import MathResearch.Insertion.Patch
import MathResearch.Minimum

/-!
# Three words for which all insertions preserve the nesting index
-/

namespace MathResearch.Nesting.Word

open Finset
/-! The five- and eleven-letter examples are from the 2014 thesis, pp. 42–43.
    The last word is the counterexample in the minimum-length note. -/

theorem five_stable : five.Stable 4 := by
  intro g j hj
  have := hj.sizes.2.2.1
  omega

theorem eleven_stable : eleven.Stable 9 := by
  intro g j hj
  have := hj.sizes.2.2.2
  omega

/-- Gaps are numbered 0 through 40. The last field gives the four old
    letters kept, numbered 0 = A through 19 = T. -/
private def rectangles : List (Patch 20) := [
  ⟨⟨0, 13, by decide, by decide⟩, 0, 27, [0, 4, 7, 12]⟩,
  ⟨⟨0, 28, by decide, by decide⟩, 0, 40, [0, 1, 2, 3]⟩,
  ⟨⟨0, 13, by decide, by decide⟩, 1, 26, [1, 4, 7, 12]⟩,
  ⟨⟨0, 13, by decide, by decide⟩, 2, 17, [2, 4, 7, 12]⟩,
  ⟨⟨0, 13, by decide, by decide⟩, 3, 16, [3, 4, 7, 12]⟩,
  ⟨⟨0, 33, by decide, by decide⟩, 4, 40, [4, 5, 6, 8]⟩,
  ⟨⟨0, 36, by decide, by decide⟩, 7, 40, [7, 9, 10, 11]⟩,
  ⟨⟨0, 22, by decide, by decide⟩, 10, 25, [10, 14, 16, 17]⟩,
  ⟨⟨0, 0, by decide, by decide⟩, 12, 12, [12, 13, 14, 15]⟩,
  ⟨⟨0, 40, by decide, by decide⟩, 12, 40, [12, 13, 14, 15]⟩,
  ⟨⟨1, 27, by decide, by decide⟩, 1, 27, [0, 1, 2, 3]⟩,
  ⟨⟨1, 28, by decide, by decide⟩, 4, 32, [0, 4, 7, 12]⟩,
  ⟨⟨2, 18, by decide, by decide⟩, 2, 26, [0, 1, 2, 3]⟩,
  ⟨⟨2, 21, by decide, by decide⟩, 6, 26, [0, 1, 6, 8]⟩,
  ⟨⟨2, 26, by decide, by decide⟩, 10, 26, [0, 1, 10, 11]⟩,
  ⟨⟨2, 27, by decide, by decide⟩, 14, 29, [1, 14, 16, 17]⟩,
  ⟨⟨3, 17, by decide, by decide⟩, 3, 17, [0, 1, 2, 3]⟩,
  ⟨⟨3, 18, by decide, by decide⟩, 5, 31, [2, 5, 7, 12]⟩,
  ⟨⟨3, 18, by decide, by decide⟩, 6, 20, [2, 6, 7, 12]⟩,
  ⟨⟨4, 17, by decide, by decide⟩, 8, 19, [3, 8, 9, 12]⟩,
  ⟨⟨4, 4, by decide, by decide⟩, 16, 16, [0, 1, 2, 3]⟩,
  ⟨⟨5, 32, by decide, by decide⟩, 5, 32, [4, 5, 6, 8]⟩,
  ⟨⟨5, 33, by decide, by decide⟩, 7, 35, [0, 4, 7, 12]⟩,
  ⟨⟨6, 30, by decide, by decide⟩, 14, 31, [4, 5, 14, 15]⟩,
  ⟨⟨6, 32, by decide, by decide⟩, 18, 33, [0, 5, 16, 17]⟩,
  ⟨⟨7, 20, by decide, by decide⟩, 8, 20, [0, 1, 6, 8]⟩,
  ⟨⟨7, 21, by decide, by decide⟩, 9, 34, [2, 6, 9, 12]⟩,
  ⟨⟨8, 35, by decide, by decide⟩, 9, 35, [7, 9, 10, 11]⟩,
  ⟨⟨8, 36, by decide, by decide⟩, 12, 39, [0, 4, 7, 12]⟩,
  ⟨⟨9, 20, by decide, by decide⟩, 11, 24, [2, 8, 11, 12]⟩,
  ⟨⟨9, 9, by decide, by decide⟩, 19, 19, [0, 1, 6, 8]⟩,
  ⟨⟨10, 34, by decide, by decide⟩, 18, 34, [7, 9, 16, 18]⟩,
  ⟨⟨10, 35, by decide, by decide⟩, 21, 37, [0, 4, 9, 17]⟩,
  ⟨⟨11, 25, by decide, by decide⟩, 11, 25, [0, 1, 10, 11]⟩,
  ⟨⟨11, 26, by decide, by decide⟩, 13, 38, [2, 6, 10, 13]⟩,
  ⟨⟨12, 25, by decide, by decide⟩, 15, 28, [2, 6, 11, 15]⟩,
  ⟨⟨12, 12, by decide, by decide⟩, 24, 24, [0, 1, 10, 11]⟩,
  ⟨⟨13, 39, by decide, by decide⟩, 13, 39, [12, 13, 14, 15]⟩,
  ⟨⟨13, 40, by decide, by decide⟩, 27, 40, [0, 4, 7, 12]⟩,
  ⟨⟨14, 38, by decide, by decide⟩, 21, 38, [12, 13, 17, 18]⟩,
  ⟨⟨14, 39, by decide, by decide⟩, 27, 40, [0, 4, 7, 13]⟩,
  ⟨⟨15, 29, by decide, by decide⟩, 15, 29, [4, 5, 14, 15]⟩,
  ⟨⟨15, 30, by decide, by decide⟩, 18, 33, [0, 14, 16, 17]⟩,
  ⟨⟨16, 29, by decide, by decide⟩, 22, 30, [0, 15, 18, 19]⟩,
  ⟨⟨16, 16, by decide, by decide⟩, 28, 28, [4, 5, 14, 15]⟩,
  ⟨⟨19, 31, by decide, by decide⟩, 22, 33, [2, 3, 16, 18]⟩,
  ⟨⟨19, 34, by decide, by decide⟩, 23, 36, [0, 4, 16, 19]⟩,
  ⟨⟨22, 37, by decide, by decide⟩, 23, 37, [2, 3, 17, 19]⟩,
  ⟨⟨22, 38, by decide, by decide⟩, 27, 40, [0, 4, 7, 17]⟩,
  ⟨⟨23, 31, by decide, by decide⟩, 23, 36, [0, 14, 18, 19]⟩,
  ⟨⟨23, 23, by decide, by decide⟩, 30, 30, [2, 3, 16, 18]⟩,
  ⟨⟨24, 37, by decide, by decide⟩, 27, 40, [0, 4, 7, 19]⟩,
  ⟨⟨24, 24, by decide, by decide⟩, 36, 36, [2, 3, 17, 19]⟩,
  ⟨⟨28, 28, by decide, by decide⟩, 40, 40, [0, 1, 2, 3]⟩]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem checked : ∀ r ∈ rectangles, r.valid witness 17 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem tiled :
    ∀ p q : Fin (2*20+1), p.val ≤ q.val → ∃ r ∈ rectangles, r.inside p.val q.val := by
  decide +kernel

/-- This holds at every one of the 861 gap pairs. -/
theorem witness_stable : witness.Stable 17 :=
  stable_by_patches index_seventeen rectangles checked tiled

theorem witness_extension (g : Gaps 20) : (witness.augment g).HasIndex 17 := by
  obtain ⟨j,hj⟩ := (witness.augment g).has_index
  have eq : j = 17 :=
    Nat.le_antisymm (witness_stable g j hj) (insertion_bounds index_seventeen hj).1
  exact eq ▸ hj

end MathResearch.Nesting.Word
