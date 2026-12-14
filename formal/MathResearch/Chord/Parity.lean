import MathResearch.Chord.Annulus

/-!
# Exact Euler identity

Eliminating a linked pair in a symmetric binary matrix with zero
diagonal removes two independent bits from the output. Induction on
the rows still in use establishes even rank, so the quotient in the
definition of genus is exact.
-/

namespace MathResearch.Chord

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Mat ι} {x z : ι}

/-- Clear rows and columns x and z by the alternating pivot on that pair. -/
private def eliminate (M : Mat ι) (x z i j : ι) : Bit :=
  M i j + (M i x * M z j + M i z * M x j)

private def adjust (M : Mat ι) (x z : ι) (f : ι → Bit) (a b : Bit) (i : ι) : Bit :=
  f i + (M i x * b + M i z * a)

omit [Fintype ι] [DecidableEq ι] in
private theorem undo_adjust (f : ι → Bit) (a b : Bit) :
    adjust M x z (adjust M x z f a b) a b = f := by
  funext i
  simp [adjust]

omit [DecidableEq ι] in
private theorem eval_eliminate (v : ι → Bit) :
    eval (eliminate M x z) v = adjust M x z (eval M v) (eval M v x) (eval M v z) := by
  funext i
  simp only [eval, eliminate, adjust, add_mul, mul_assoc, sum_add_distrib, mul_sum]

private theorem adjust_mem {f : ι → Bit} (hf : f ∈ outputs M) (a b : Bit) :
    adjust M x z f a b ∈ outputs M := by
  obtain ⟨v,rfl⟩ := mem_outputs.mp hf
  refine mem_outputs.mpr ⟨v + (point x b + point z a), ?_⟩
  funext i
  simp [eval_add, adjust]

private theorem eliminate_rank (diag : ∀ i, M i i = 0) (sym : ∀ i j, M i j = M j i)
    (h : M x z = 1) : rank M = rank (eliminate M x z) + 2 := by
  let N := eliminate M x z
  let P := outputs N ×ˢ (univ : Finset (Bit × Bit))
  let join := fun p : (ι → Bit) × Bit × Bit => adjust M x z p.1 p.2.1 p.2.2
  have zx : M z x = 1 := (sym z x).trans h
  have clear {f : ι → Bit} (hf : f ∈ outputs N) : f x = 0 ∧ f z = 0 := by
    obtain ⟨v,rfl⟩ := mem_outputs.mp hf
    simp [N,eval_eliminate,adjust,diag,h,zx]
  have inj : Set.InjOn join ↑P := by
    rintro ⟨f,a,b⟩ hf ⟨g,c,d⟩ hg eq
    obtain ⟨fx,fz⟩ := clear (f := f) (mem_product.mp hf).1
    obtain ⟨gx,gz⟩ := clear (f := g) (mem_product.mp hg).1
    have e1 : a = c := by simpa [join, adjust, fx, gx, diag, h] using congrFun eq x
    have e2 : b = d := by simpa [join, adjust, fz, gz, diag, zx] using congrFun eq z
    subst c d
    have e : f = g := by
      simpa only [join, undo_adjust] using congrArg (fun u => adjust M x z u a b) eq
    exact e ▸ rfl
  have all : outputs M = P.image join := by
    ext f
    constructor
    · intro hf
      obtain ⟨v,rfl⟩ := mem_outputs.mp hf
      refine mem_image.mpr ⟨(eval N v, eval M v x, eval M v z),
        mem_product.mpr ⟨eval_mem N v, mem_univ _⟩, ?_⟩
      simp only [join, N, eval_eliminate, undo_adjust]
    · intro hf
      obtain ⟨⟨g,a,b⟩,hp,rfl⟩ := mem_image.mp hf
      obtain ⟨v,rfl⟩ := mem_outputs.mp (mem_product.mp hp).1
      apply adjust_mem
      rw [show eval N v = _ from eval_eliminate v]
      exact adjust_mem (eval_mem M v) _ _
  have count : (outputs M).card = (outputs N).card * 4 := by
    rw [all, card_image_of_injOn inj]
    simp [P, Fintype.card_prod, Bit, ZMod.card]
  exact (congrArg (Nat.log 2) count).trans (log_four N)

/-- An alternating binary matrix has even rank. -/
theorem even_rank (diag : ∀ i, M i i = 0) (sym : ∀ i j, M i j = M j i) :
    ∃ g, rank M = 2 * g := by
  suffices ∀ S : Finset ι, ∀ A : Mat ι, (∀ i, A i i = 0) → (∀ i j, A i j = A j i) →
      (∀ i, i ∉ S → ∀ j, A i j = 0) → ∃ g, rank A = 2 * g by
    exact this univ M diag sym (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro A d s supp
    by_cases zero : ∀ i j, A i j = 0
    · have ev (v : ι → Bit) : eval A v = 0 := by
        funext i
        simp [eval, zero]
      have out : outputs A = {0} := by ext f; simp [mem_outputs, ev, eq_comm]
      exact ⟨0, by simp [rank, out]⟩
    push_neg at zero
    obtain ⟨x,z,h⟩ := zero
    have bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide +kernel
    have one := (bit (A x z)).resolve_left h
    have hx : x ∈ S := by
      by_contra hn
      exact h (supp x hn z)
    let N := eliminate A x z
    have nd (i : ι) : N i i = 0 := by
      simp only [N, eliminate, d, s z i, s x i, mul_comm (A i z) (A i x), twice, zero_add]
    have ns (i j : ι) : N i j = N j i := by
      unfold N eliminate
      rw [s i j, s j x, s j z, s i x, s i z, s z j, s x j]
      ac_rfl
    have nz (i : ι) (hi : i ∉ S.erase x) (j : ι) : N i j = 0 := by
      by_cases ix : i = x
      · simp [ix, N, eliminate, d, one]
      · have hn : i ∉ S := fun hi' => hi (mem_erase.mpr ⟨ix,hi'⟩)
        simp [N, eliminate, supp i hn]
    obtain ⟨g,hg⟩ := ih (S.erase x) (erase_ssubset hx) N nd ns nz
    refine ⟨g+1, ?_⟩
    have inc : rank A = rank N + 2 := eliminate_rank d s one
    omega

/-- Euler's equation without division for a disk and its untwisted bands. -/
theorem Disk.euler (D : Disk ι) : 2 * D.genus + D.boundaries = Fintype.card ι + 1 := by
  have count := D.boundary_rank
  obtain ⟨g,hg⟩ := even_rank D.diagonal D.symmetric
  rw [D.genus_eq]
  unfold handles
  omega

/-- Euler's equation for every choice of the n annular attachments. -/
theorem Diagram.euler {n : ℕ} (w : Diagram n) (s : Choice n) :
    2 * w.genus s + (w.disk s).boundaries = n + 2 := by
  simpa only [genus, Fintype.card_option, Fintype.card_fin] using (w.disk s).euler

end MathResearch.Chord
