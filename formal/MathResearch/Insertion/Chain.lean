import MathResearch.Insertion.Regions
import MathResearch.Blocks

/-!
# Increasing chains of crossing pairs for the repeat recurrence
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h k a b : ℕ} {w : Word n}
  {T V U X Y Z : Finset (Fin n)} {x y z : Fin n}

/-- The first half goes from x to y. The second half has the same order. -/
structure Chain (w : Word n) (x y : Fin n) (T : Finset (Fin n)) : Prop where
  fst : x ∈ T
  lst : y ∈ T
  lo : ∀ i ∈ T, w.l x ≤ w.l i
  hi : ∀ i ∈ T, w.l i ≤ w.l y
  cross : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → w.Cross i j

theorem Chain.r_mono (hc : Chain w x y T) {i j : Fin n}
    (hi : i ∈ T) (hj : j ∈ T) (le : w.l i ≤ w.l j) : w.r i ≤ w.r j := by
  by_cases h : i = j
  · subst i; exact le_rfl
  have hl := mt (w.left_unique i j) h
  have hi' := w.ordered i
  have hj' := w.ordered j
  have hit := hc.cross _ hi _ hj h
  unfold Cross Hits at hit
  omega

theorem Chain.bounds (hc : Chain w x y T) {i : Fin n} (hi : i ∈ T) :
    w.l x ≤ w.l i ∧ w.l i ≤ w.l y ∧ w.r x ≤ w.r i ∧ w.r i ≤ w.r y :=
  ⟨hc.lo _ hi,hc.hi _ hi,hc.r_mono hc.fst hi (hc.lo _ hi),hc.r_mono hi hc.lst (hc.hi _ hi)⟩

theorem Chain.middle (hc : Chain w x y T) : w.l y < w.r x :=
  (show w.Uniform T from .inl hc.cross).halves y hc.lst x hc.fst

def Follows (w : Word n) (x y z : Fin n) :=
  w.l y < w.l z ∧ w.l z < w.r x ∧ w.r y < w.r z

theorem Chain.drop_last (hc : Chain w x z T) (ne : x ≠ z) :
    ∃ y, Chain w x y (T.erase z) ∧ Follows w x y z := by
  have hx : x ∈ T.erase z := mem_erase.mpr ⟨ne,hc.fst⟩
  obtain ⟨y,hy,last⟩ := exists_max_image _ w.l (show (T.erase z).Nonempty from ⟨x,hx⟩)
  obtain ⟨hyz,hy'⟩ := mem_erase.mp hy
  have bd := hc.bounds hy'
  refine ⟨y,⟨hx,hy,fun i hi => hc.lo _ (mem_erase.mp hi).2,last,?_⟩,?_⟩
  · exact fun i hi j hj => hc.cross _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2
  · exact ⟨lt_of_le_of_ne bd.2.1 (mt (w.left_unique _ _) hyz),hc.middle,
      lt_of_le_of_ne bd.2.2.2 (mt (w.right_unique _ _) hyz)⟩

theorem Chain.append (hc : Chain w x y T) (hf : Follows w x y z) :
    Chain w x z (insert z T) := by
  unfold Follows at hf
  have ext (i : Fin n) (hi : i ∈ T) : w.Cross i z := by
    have := hc.bounds hi
    unfold Cross Hits
    omega
  refine ⟨mem_insert_of_mem hc.fst,mem_insert_self _ _,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have := hc.lo _ hc.lst
      omega
    exact hc.lo _ hi
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    exact (hc.hi _ hi).trans hf.1.le
  · intro i hi j hj ne
    rcases mem_insert.mp hi with rfl | h₁ <;> rcases mem_insert.mp hj with rfl | h₂
    · contradiction
    · exact ⟨(ext _ h₂).2,(ext _ h₂).1⟩
    · exact ext _ h₁
    · exact hc.cross _ h₁ _ h₂ ne

def A (w : Word n) (h : ℕ) (x y : Fin n) (k : ℕ) :=
  ∃ T U V, Chain w x y T ∧ Gap w h T (w.l x+1) (w.l y) U ∧
    Gap w h T (w.r x+1) (w.r y) V ∧ T.card + U.card + V.card = k

theorem A.base (w : Word n) (x : Fin n) (h : ℕ) : A w h x x 1 := by
  refine ⟨{x},∅,∅,?_,⟨by simp [Span],empty_clear _ _,by simp [Free]⟩,
    ⟨by simp [Span],empty_clear _ _,by simp [Free]⟩,by simp⟩
  constructor <;> simp

theorem A.same (ha : A w h x x k) : k = 1 := by
  obtain ⟨T,U,V,hc,h₁,h₂,he⟩ := ha
  have ht : T = {x} := by
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => w.left_unique _ _ (le_antisymm (hc.hi _ hy) (hc.lo _ hy)),
      fun e => e.symm ▸ hc.fst⟩
  rw [ht,h₁.span.empty (by omega),h₂.span.empty (by omega)] at he
  simpa using he.symm

theorem A.last (ha : A w h x z k) (ne : x ≠ z) :
    ∃ (y : Fin n) (i j l : ℕ), Follows w x y z ∧ A w h x y i ∧
      F w h (w.l y+1) (w.l z) j ∧ F w h (w.r y+1) (w.r z) l ∧ k = i+1+j+l := by
  obtain ⟨T,U,V,hc,h₁,h₂,he⟩ := ha
  obtain ⟨y,prev,hf⟩ := hc.drop_last ne
  have hy := (mem_erase.mp prev.lst).2
  obtain ⟨L,P,hL,hP,_,c₁⟩ := h₁.cut_left hy
  obtain ⟨R,Q,hR,hQ,_,c₂⟩ := h₂.cut_right hy
  have hp := card_pos.mpr (show T.Nonempty from ⟨z,hc.lst⟩)
  have cc := card_erase_of_mem hc.lst
  refine ⟨y,_,_,_,hf,⟨_,L,R,prev,?_,?_,rfl⟩,hP.score,hQ.score,by omega⟩
  · exact ⟨hL.span,hL.low,hL.free.shrink (erase_subset _ _) Subset.rfl⟩
  · exact ⟨hR.span,hR.low,hR.free.shrink (erase_subset _ _) Subset.rfl⟩

end MathResearch.Nesting.Word.Intervals
