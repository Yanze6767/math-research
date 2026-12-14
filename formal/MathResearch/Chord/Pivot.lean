import MathResearch.Chord.Binary

/-!
# Moving one band

Only one row and one column change. Two extra bits suffice to encode
every new output. If a previously isolated pair becomes linked, and
one of these indices is the changed band, all four extensions occur.
-/

namespace MathResearch.Chord

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Mat ι} {x z : ι}

def Away (M N : Mat ι) (x : ι) : Prop :=
  ∀ i j, i ≠ x → j ≠ x → M i j = N i j

def Isolated (M : Mat ι) (x : ι) : Prop := ∀ i, M i x = 0 ∧ M x i = 0

omit [Fintype ι] [DecidableEq ι] in
theorem Away.symm (h : Away M N x) : Away N M x :=
  fun i j a b => (h i j a b).symm

theorem Away.evaluate (h : Away M N x) (v : ι → Bit) {i : ι} (ne : i ≠ x) :
    eval N v i = eval M v i + (M i x + N i x) * v x := by
  let g := fun j => if j = x then (M i x + N i x) * v x else 0
  have sum : ∑ j, g j = (M i x + N i x) * v x := by simp [g]
  unfold eval
  rw [← sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases e : j = x
  · subst j
    simp [g, add_mul]
  · simp [g, e, h i j ne e]

/-- First extra bit gives the new input at the changed index. The
second one records the output there. -/
def pack (M N : Mat ι) (x : ι) (p : (ι → Bit) × Bit × Bit) (i : ι) : Bit :=
  if i = x then p.2.2 else p.1 i + (M i x + N i x) * p.2.1

theorem Away.card_le (h : Away M N x) : (outputs N).card ≤ (outputs M).card * 4 := by
  let P := outputs M ×ˢ (univ : Finset (Bit × Bit))
  have sub : outputs N ⊆ P.image (pack M N x) := by
    intro f hf
    obtain ⟨v, rfl⟩ := mem_outputs.mp hf
    refine mem_image.mpr ⟨(eval M v, v x, eval N v x),
      mem_product.mpr ⟨eval_mem M v, mem_univ _⟩, ?_⟩
    funext i
    by_cases e : i = x
    · simp [pack, e]
    · simp [pack, e, h.evaluate v e]
  have size : P.card = (outputs M).card * 4 := by
    simp [P, Fintype.card_prod, Bit, ZMod.card]
  exact (card_le_card sub).trans (card_image_le.trans size.le)

theorem log_four (M : Mat ι) :
    Nat.log 2 ((outputs M).card * 4) = rank M + 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, ← mul_assoc, Nat.log_mul_base (by decide)
    (Nat.mul_ne_zero (output_pos M).ne' (by decide)), Nat.log_mul_base (by decide) (output_pos M).ne']
  rfl

theorem Away.step (h : Away M N x) : handles N ≤ handles M + 1 := by
  have le : rank N ≤ rank M + 2 := (Nat.log_mono_right h.card_le).trans (log_four M).le
  unfold handles
  omega

omit [DecidableEq ι] in
theorem Isolated.zero (h : Isolated M x) {f : ι → Bit} (hf : ∃ v, eval M v = f) :
    f x = 0 := by
  obtain ⟨v, rfl⟩ := hf
  simp [eval, fun i => (h i).2]

/-- When both old indices are isolated, the two bits can be recovered
from two coordinates. -/
theorem pack_inj (ix : Isolated M x) (iz : Isolated M z) (ne : z ≠ x) (link : N z x = 1) :
    Set.InjOn (pack M N x) ↑(outputs M ×ˢ (univ : Finset (Bit × Bit))) := by
  rintro ⟨f, a, b⟩ hf ⟨g, c, d⟩ hg eq
  have f0 := mem_outputs.mp (mem_product.mp hf).1
  have g0 := mem_outputs.mp (mem_product.mp hg).1
  have e1 : b = d := by simpa [pack] using congrFun eq x
  have e2 : a = c := by
    have ff : f z = 0 := iz.zero f0
    have gg : g z = 0 := iz.zero g0
    simpa [pack, ne, ff, gg, (ix z).1, link] using congrFun eq z
  subst d c
  have eg : f = g := by
    funext i
    by_cases e : i = x
    · exact e.symm ▸ (ix.zero f0).trans (ix.zero g0).symm
    · simpa [pack, e] using congrFun eq i
  exact eg ▸ rfl

theorem Away.rise (h : Away M N x) (ix : Isolated M x) (iz : Isolated M z)
    (ne : z ≠ x) (xz : N x z = 1) (zx : N z x = 1) :
    handles N = handles M + 1 := by
  have incl : Set.MapsTo (pack M N x) ↑(outputs M ×ˢ (univ : Finset (Bit × Bit))) ↑(outputs N) := by
    rintro ⟨f, a, b⟩ hp
    obtain ⟨v, rfl⟩ := mem_outputs.mp (mem_product.mp hp).1
    let u := v + point x (v x + a)
    have ux : u x = a := by simp [u, point]
    have mu : eval M u = eval M v := by
      funext i
      simp [u, eval_add, (ix i).1]
    apply mem_outputs.mpr
    refine ⟨u + point z (eval N u x + b), ?_⟩
    funext i
    by_cases e : i = x
    · subst i
      simp [eval_add, xz, pack]
    · have nz : N i z = 0 := (h i z e ne).symm.trans (iz i).1
      simp [eval_add, nz, pack, e, h.evaluate u e, mu, ux]
  have lower := card_le_card_of_injOn _ incl (pack_inj ix iz ne zx)
  have eq : (outputs N).card = (outputs M).card * 4 := by
    apply le_antisymm h.card_le
    simpa [Fintype.card_prod, Bit, ZMod.card] using lower
  have er : rank N = rank M + 2 := by rw [← log_four M, ← eq]; rfl
  unfold handles
  omega

end MathResearch.Chord
