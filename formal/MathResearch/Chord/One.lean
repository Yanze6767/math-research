import MathResearch.Chord.Binary

/-!
# Recognizing one handle

A symmetric binary matrix of the form uᵢvⱼ + vᵢuⱼ has at most four
outputs. A linked pair forces at least four. These two bounds give
the exact genus of the mixed attachment.
-/

namespace MathResearch.Chord

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Mat ι}

theorem pair_upper (u v : ι → Bit) (shape : ∀ i j, M i j = u i * v j + v i * u j) :
    (outputs M).card ≤ 4 := by
  let F : Bit × Bit → (ι → Bit) := fun c i => u i * c.1 + v i * c.2
  have sub : outputs M ⊆ univ.image F := by
    intro f hf
    obtain ⟨t, rfl⟩ := mem_outputs.mp hf
    refine mem_image.mpr ⟨(∑ j, v j * t j, ∑ j, u j * t j), mem_univ _, ?_⟩
    funext i
    simp only [F, eval, shape, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  have small := (card_le_card sub).trans card_image_le
  simpa [Fintype.card_prod, Bit, ZMod.card] using small

theorem pair_lower {x y : ι} (xx : M x x = 0) (yy : M y y = 0)
    (xy : M x y = 1) (yx : M y x = 1) : 4 ≤ (outputs M).card := by
  let F : Bit × Bit → (ι → Bit) := fun c => eval M (point x c.1 + point y c.2)
  have incl : Set.MapsTo F ↑(univ : Finset (Bit × Bit)) ↑(outputs M) :=
    fun _ _ => eval_mem M _
  have inj : Function.Injective F := by
    intro p q h
    apply Prod.ext
    · simpa [F, eval_add, yx, yy] using congrFun h y
    · simpa [F, eval_add, xy, xx] using congrFun h x
  simpa [Bit, Fintype.card_prod, ZMod.card] using card_le_card_of_injOn _ incl inj.injOn

theorem exactly_one (h : (outputs M).card = 4) : handles M = 1 := by
  unfold handles rank
  rw [h, show (4 : ℕ) = 2 ^ 2 from rfl, Nat.log_pow (by decide : 1 < 2)]

end MathResearch.Chord
