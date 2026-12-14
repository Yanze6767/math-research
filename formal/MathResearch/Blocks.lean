import MathResearch.Nesting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Agreement with the consecutive-block and maximality conventions

A literal block consists of all its first copies followed by all its
second copies in equal or reversed order, with no foreign endpoint in
the span. Prove that the pairwise endpoint definition has that meaning.
Then show that the union removed in a round agrees with the union
over inclusion-maximal literal blocks alone.
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n : ℕ} (w : Word n)

/-- Every first occurrence comes before every second occurrence. -/
def Halves (U : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, w.l x < w.r y

/-- The two halves list the same letters in equal order or in reverse. -/
def OrderedHalves (U : Finset (Fin n)) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, w.l x < w.l y → w.r x < w.r y) ∨
  (∀ x ∈ U, ∀ y ∈ U, w.l x < w.l y → w.r y < w.r x)

/-- No endpoint of a live letter outside `U` can lie between the first
and last endpoints of `U`, including any possible gap between halves. -/
def Contiguous (S U : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ S,
    ((w.l x < w.l y ∧ w.l y < w.r z) ∨ (w.l x < w.r y ∧ w.r y < w.r z)) → y ∈ U

def LiteralBlock (S U : Finset (Fin n)) : Prop :=
  U.Nonempty ∧ U ⊆ S ∧ w.Halves U ∧ w.OrderedHalves U ∧ w.Contiguous S U

def MaxBlock (S U : Finset (Fin n)) : Prop :=
  w.LiteralBlock S U ∧ ∀ V, w.LiteralBlock S V → U ⊆ V → V = U

variable {w} {S U R : Finset (Fin n)}

theorem Uniform.halves (h : w.Uniform U) : w.Halves U := by
  intro x hx y hy
  have lx := w.ordered x
  have ly := w.ordered y
  by_cases e : x = y
  · subst y; exact lx
  rcases h with a | a
  · have := a x hx y hy e
    unfold Cross Hits at this
    omega
  · have := a x hx y hy e
    unfold Contains at this
    omega

theorem Uniform.ordered (h : w.Uniform U) : w.OrderedHalves U := by
  rcases h with a | a
  · left
    intro x hx y hy lt
    have := a x hx y hy (by rintro rfl; omega)
    unfold Cross Hits at this
    omega
  · right
    intro x hx y hy lt
    have := a x hx y hy (by rintro rfl; omega)
    unfold Contains at this
    omega

theorem uniform_of_order (half : w.Halves U) (ord : w.OrderedHalves U) : w.Uniform U := by
  rcases ord with a | a
  · left
    intro x hx y hy e
    have xy := half x hx y hy
    have yx := half y hy x hx
    have neq := mt (w.left_unique x y) e
    unfold Cross Hits
    rcases lt_or_gt_of_ne neq with h | h
    · have := a x hx y hy h
      omega
    · have := a y hy x hx h
      omega
  · right
    intro x hx y hy e
    rcases lt_or_gt_of_ne (mt (w.left_unique x y) e) with h | h
    · exact Or.inl ⟨h, a x hx y hy h⟩
    · exact Or.inr ⟨h, a y hy x hx h⟩

/-- Endpoints strictly between `l x` and `r z` lie inside at least
one of the two intervals when the intervals intersect. -/
theorem block_iff_literal : w.Block S U ↔ w.LiteralBlock S U := by
  constructor
  · rintro ⟨ne, sub, uni, closed⟩
    refine ⟨ne, sub, uni.halves, uni.ordered, ?_⟩
    intro x hx z hz y hy inner
    have overlap := uni.halves z hz x hx
    have : w.Hits x y ∨ w.Hits z y := by unfold Hits; omega
    exact this.elim (closed x hx y hy) (closed z hz y hy)
  · rintro ⟨ne, sub, half, ord, span⟩
    exact ⟨ne, sub, uniform_of_order half ord, fun x hx y hy => span x hx x hx y hy⟩

/-- Enlarge any block to a block of largest cardinality among its
supersets in the current restriction. -/
theorem LiteralBlock.extend (h : w.LiteralBlock S U) :
    ∃ V, w.MaxBlock S V ∧ U ⊆ V := by
  classical
  let family := S.powerset.filter fun V => w.LiteralBlock S V ∧ U ⊆ V
  have member : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr h.2.1, h, Subset.rfl⟩
  obtain ⟨V, hv, best⟩ := exists_max_image family Finset.card ⟨U, member⟩
  obtain ⟨_, block, sub⟩ := mem_filter.mp hv
  refine ⟨V, ⟨block, ?_⟩, sub⟩
  intro T ht st
  have ht' : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr ht.2.1, ht, sub.trans st⟩
  exact (Finset.eq_of_subset_of_card_le st (best T ht')).symm

theorem round_iff_maximal :
    w.Round S R ↔ ∀ x, x ∈ R ↔ ∃ U, w.MaxBlock S U ∧ x ∈ U := by
  have eq : ∀ x, (∃ U, w.Block S U ∧ x ∈ U) ↔ (∃ U, w.MaxBlock S U ∧ x ∈ U) := by
    intro x
    constructor
    · rintro ⟨U, hu, hx⟩
      obtain ⟨V, hv, su⟩ := (block_iff_literal.mp hu).extend
      exact ⟨V, hv, su hx⟩
    · rintro ⟨U, hu, hx⟩
      exact ⟨U, block_iff_literal.mpr hu.1, hx⟩
  exact ⟨fun h x => (h x).trans (eq x), fun h x => (h x).trans (eq x).symm⟩

end MathResearch.Nesting.Word
