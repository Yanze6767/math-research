import MathResearch.Edge.Propagation

/-!
# The minimum property at genus one forces a complete interlacement graph
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : Disk ι}

theorem vertex_cut (z : ∀ k ≤ D.slots, Vanishes D k) (i : ι) :
    ∃ f : ι → Bit, ∀ j l, D.matrix j l * (f j + f l) =
      parity D j * point i 1 l + point i 1 j * parity D l := by
  have b := D.bounds i false
  obtain ⟨s,hs⟩ := z _ b.le
  obtain ⟨t,ht⟩ := z (D.pos i false + 1) b
  refine ⟨delta s t, ?_⟩
  intro j l
  have e := cut_difference D s t (D.pos i false) (D.pos i false+1) j l
  rw [hs,ht,straddles_step,straddles_step] at e
  have eq : ∀ a b c : Bit, 0 + 0 = a + b + c → a = b + c := by decide +kernel
  exact eq _ _ _ e

theorem odd_link (z : ∀ k ≤ D.slots, Vanishes D k) (i j : ι) (ne : i ≠ j)
    (odd : parity D j = 1) : D.matrix i j = 1 := by
  obtain ⟨f,h⟩ := vertex_cut z i
  refine (zero_one _).resolve_left ?_
  intro e
  have a := h i j
  simp [point,e,odd,Ne.symm ne] at a

theorem no_even (z : ∀ k ≤ D.slots, Vanishes D k) (hn : parity D ≠ 0) (v : ι) :
    parity D v = 1 := by
  refine (zero_one _).resolve_left ?_
  intro ev
  obtain ⟨i,iv,oi⟩ := odd_elsewhere hn v
  obtain ⟨j,ji,oj⟩ := odd_elsewhere hn i
  have jv : j ≠ v := by rintro rfl;rw [ev] at oj;contradiction
  obtain ⟨f,h⟩ := vertex_cut z i
  have a := h i j
  have b := h v i
  have c := h v j
  rw [odd_link z _ _ ji.symm oj] at a
  rw [odd_link z _ _ iv.symm oi] at b
  rw [odd_link z _ _ jv.symm oj] at c
  simp [point,ji,iv.symm,ev,oj] at a b c
  have t : ∀ x y u : Bit, x + y = 1 → u + x = 0 → u + y = 0 → False := by decide +kernel
  exact t _ _ _ a b c

theorem clique_of_minimum (act : Active D) (prop : FirstProperty D) (torus : Torus D)
    (start : ∃ k < D.slots, HasSingle D k) :
    ∀ i j, i ≠ j → D.matrix i j = 1 := by
  have z := all_gaps act prop torus start
  obtain ⟨_,_,_,h⟩ := start
  exact fun i j hij => odd_link z i j hij (no_even z (degree_nonzero h) j)

end MathResearch.Rigid.Edge
