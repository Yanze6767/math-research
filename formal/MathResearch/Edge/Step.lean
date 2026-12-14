import MathResearch.Edge.One

/-!
# Propagating unifaciality past a nonisolated visit
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

open Form
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (D : Disk ι) (s t : Mask ι) (k h : ℕ)

def delta (j : ι) := bit (s j) + bit (t j)

theorem cut_difference (j l : ι) :
    cut D s k j l + cut D t h j l =
    D.matrix j l * (delta s t j + delta s t l) +
    parity D j * (straddles D k l + straddles D h l) +
    (straddles D k j + straddles D h j) * parity D l := by
  rw [cut_formula,cut_formula,add_add_add_comm,add_add_add_comm (matrix D s _ _),← add_mul,← mul_add]
  rw [core,core,add_add_add_comm (crossTerm _ _ _ + _),twice,zero_add,← mul_add,add_add_add_comm 1,twice,zero_add,
    add_add_add_comm (bit (s j))]
  rfl

theorem straddles_step (i : ι) (b : Bool) (j : ι) :
    straddles D (D.pos i b) j + straddles D (D.pos i b+1) j = point i 1 j := by
  have a := D.walk_step 0 (point j 1) i b
  have e (k : ℕ) : D.walk 0 (point j 1) k = straddles D k j := by
    simp [Disk.walk,point,straddles,mul_ite]
  rw [e,e] at a
  rw [a,twice_left]
  simp [point,eq_comm]

def swapBit (i : ι) : Mask ι := fun j => if j = i then !s j else s j

omit [Fintype ι] in
theorem delta_swap (i j : ι) : delta s (swapBit s i) j = point i 1 j := by
  by_cases e : j = i
  · subst j
    cases b : s i <;> simp [delta,swapBit,point,bit,b]
  · simp [delta,swapBit,point,e]

variable {D s k} {i : ι} {b : Bool}

theorem across_row (hk : D.pos i b = k) (z : cut D s k = 0)
    {j : ι} (ne : j ≠ i) (l : ι) :
    cut D (swapBit s i) (k+1) j l = (D.matrix j i + parity D j) * point i 1 l := by
  subst k
  have e := cut_difference D s (swapBit s i) (D.pos i b) (D.pos i b+1) j l
  rw [z,delta_swap,delta_swap,straddles_step,straddles_step] at e
  by_cases he : l = i
  · subst l
    simpa [point,ne] using e
  · simpa [point,ne,he] using e

theorem across (hk : D.pos i b = k) (z : cut D s k = 0)
    (hn : parity D ≠ 0) (ht : ∃ r, D.matrix r i = 1) :
    Unifacial D (swapBit s i) (k+1) := by
  rw [unifacial_iff]
  intro v hv
  have head (j : ι) (ne : j ≠ i) :
      parity D j * v none + (D.matrix j i + parity D j) * v (some i) = 0 := by
    have e := head_eq hv j
    simpa [eval,across_row hk z ne,point,mul_ite,ite_mul,tailBits] using e
  obtain ⟨j,hj,odd⟩ := odd_elsewhere hn i
  have a := head j hj
  obtain ⟨r,hr⟩ := ht
  have ri : r ≠ i := by rintro rfl;simp at hr
  have d := head r ri
  rw [odd] at a
  rw [hr] at d
  have test : ∀ x y a b : Bit, 1 * x + (a+1) * y = 0 →
      b * x + (1+b) * y = 0 → x = 0 := by decide +kernel
  exact test _ _ _ _ a d

end MathResearch.Rigid.Edge
