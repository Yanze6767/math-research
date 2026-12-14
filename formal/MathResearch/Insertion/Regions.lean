import MathResearch.Insertion.Heights

/-!
# Pasting and cutting independent intervals of the double occurrence word
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h k a b c d i j : ℕ} {w : Word n}
  {T V U X Y Z : Finset (Fin n)} {x y z : Fin n}

def Span (w : Word n) (a b : ℕ) (X : Finset (Fin n)) :=
  ∀ x ∈ X, a ≤ w.l x ∧ w.r x < b

def Apart (w : Word n) (X Y : Finset (Fin n)) :=
  ∀ x ∈ X, ∀ y ∈ Y, w.r x < w.l y

def CutAt (w : Word n) (c : ℕ) (X : Finset (Fin n)) :=
  ∀ x ∈ X, w.r x < c ∨ c ≤ w.l x

theorem Span.widen (hs : Span w a b X) (l : i ≤ a) (r : b ≤ j) :
    Span w i j X :=
  fun _ hx => ⟨l.trans (hs _ hx).1, (hs _ hx).2.trans_le r⟩

theorem Span.subset (hs : Span w a b X) (h : Y ⊆ X) : Span w a b Y :=
  fun x hx => hs x (h hx)

theorem Span.union (hs : Span w a b X) (ht : Span w a b Y) :
    Span w a b (X ∪ Y) :=
  fun x hx => (mem_union.mp hx).elim (hs x) (ht x)

theorem Span.apart (hs : Span w a b X) (ht : Span w c d Y) (le : b ≤ c) :
    Apart w X Y :=
  fun _ hx _ hy => (hs _ hx).2.trans_le (le.trans (ht _ hy).1)

theorem Span.empty (hs : Span w a b X) (le : b ≤ a) : X = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have := hs _ hx
  have := w.ordered x
  omega

theorem Apart.disjoint (h : Apart w X Y) : Disjoint X Y :=
  disjoint_left.mpr fun x hx hy => (Nat.not_lt_of_ge (w.ordered x).le) (h _ hx _ hy)

theorem Apart.no_arrows (h : Apart w X Y) (hx : x ∈ X) (hy : y ∈ Y) :
    ¬w.Hits x y ∧ ¬w.Hits y x := by
  have := h x hx y hy
  have := w.ordered x
  have := w.ordered y
  unfold Hits
  omega

theorem Apart.clear (h : Apart w X Y) (ha : Clear w k X) (hb : Clear w k Y) :
    Clear w k (X ∪ Y) := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨s,hs⟩ := hb
  let f := fun i => if i ∈ X then t i else s i
  have left : ∀ i ∈ X, f i = t i := fun i hi => if_pos hi
  have right : ∀ i ∈ Y, f i = s i :=
    fun i hi => if_neg (fun hh => disjoint_left.mp h.disjoint hh hi)
  have inward (x y : Fin n) (hx : x ∈ X) (hy : y ∈ X ∪ Y) (xy : w.Hits x y) :
      y ∈ X := (mem_union.mp hy).resolve_right fun z => (h.no_arrows hx z).1 xy
  have inward' (x y : Fin n) (hx : x ∈ Y) (hy : y ∈ X ∪ Y) (xy : w.Hits x y) :
      y ∈ Y := (mem_union.mp hy).resolve_left fun z => (h.no_arrows z hx).2 xy
  refine ⟨f,?_⟩
  constructor
  · intro x hx
    rcases mem_union.mp hx with a | a
    · rw [left _ a]; exact ht.bound _ a
    · rw [right _ a]; exact hs.bound _ a
  · intro x hx y hy xy
    rcases mem_union.mp hx with a | a
    · have b := inward x y a hy xy
      rw [left _ a,left _ b]
      exact ht.order _ a _ b xy
    · have b := inward' x y a hy xy
      rw [right _ a,right _ b]
      exact hs.order _ a _ b xy
  · intro x hx y hy z hz ne xy xz ey ez
    rcases mem_union.mp hx with a | a
    · have b := inward x y a hy xy
      have c := inward x z a hz xz
      rw [left _ a,left _ b] at ey
      rw [left _ a,left _ c] at ez
      exact ht.triple _ a _ b _ c ne xy xz ey ez
    · have b := inward' x y a hy xy
      have c := inward' x z a hz xz
      rw [right _ a,right _ b] at ey
      rw [right _ a,right _ c] at ez
      exact hs.triple _ a _ b _ c ne xy xz ey ez

theorem Span.split (hs : Span w a b U) (cut : CutAt w c U) :
    ∃ X Y, Span w a c X ∧ Span w c b Y ∧ U = X ∪ Y := by
  let X := U.filter fun x => w.r x < c
  let Y := U.filter fun x => c ≤ w.l x
  refine ⟨X,Y,?_,?_,?_⟩
  · intro x hx
    exact ⟨(hs x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  · intro y hy
    exact ⟨(mem_filter.mp hy).2,(hs y (mem_filter.mp hy).1).2⟩
  · ext x
    simp only [X,Y, mem_union,mem_filter]
    specialize cut x
    tauto

theorem Clear.add (hx : Clear w h X) (hy : Clear w h Y) (ha : Span w a b X)
    (hb : Span w c d Y) (sep : b ≤ c) :
    Clear w h (X ∪ Y) ∧ (X ∪ Y).card = X.card + Y.card :=
  ⟨(ha.apart hb sep).clear hx hy, card_union_of_disjoint (ha.apart hb sep).disjoint⟩

/-- Earlier letters in one interval avoiding a fixed set of last-round endpoints. -/
structure Gap (w : Word n) (h : ℕ) (T : Finset (Fin n)) (a b : ℕ)
    (U : Finset (Fin n)) : Prop where
  span : Span w a b U
  low : Clear w h U
  free : Free w T U

theorem Gap.split (hu : Gap w h T a b U)
    (cut : ∀ y ∈ U, Outside w c y) :
    ∃ X Y, Gap w h T a c X ∧ Gap w h T (c+1) b Y ∧ U = X ∪ Y ∧
      U.card = X.card + Y.card := by
  obtain ⟨X,Y,hx,hy,e⟩ := hu.span.split (c := c) fun y hy =>
    (cut y hy).imp_right Nat.le_of_lt
  have hy' : Span w (c+1) b Y := by
    intro y h
    have hu' : y ∈ U := e.symm ▸ mem_union_right X h
    have := cut y hu'
    have := hy y h
    have := w.ordered y
    unfold Outside at *
    omega
  subst U
  exact ⟨X,Y,⟨hx,hu.low.subset subset_union_left,hu.free.shrink Subset.rfl subset_union_left⟩,
    ⟨hy',hu.low.subset subset_union_right,hu.free.shrink Subset.rfl subset_union_right⟩,
    rfl,card_union_of_disjoint (hx.apart hy le_rfl).disjoint⟩

theorem Gap.cut_left (hu : Gap w h T a b U) (hx : x ∈ T) :
    ∃ X Y, Gap w h T a (w.l x) X ∧ Gap w h T (w.l x+1) b Y ∧ U = X ∪ Y ∧
      U.card = X.card + Y.card := hu.split fun _ hy => (hu.free _ hy _ hx).1

theorem Gap.cut_right (hu : Gap w h T a b U) (hx : x ∈ T) :
    ∃ X Y, Gap w h T a (w.r x) X ∧ Gap w h T (w.r x+1) b Y ∧ U = X ∪ Y ∧
      U.card = X.card + Y.card := hu.split fun _ hy => (hu.free _ hy _ hx).2

/-- Scores for the main table record attainable cardinalities. Taking
    the largest score in each cell gives the numerical recurrence. -/
def F (w : Word n) (h a b k : ℕ) :=
  ∃ X, Span w a b X ∧ Clear w h X ∧ X.card = k

theorem Gap.score (hu : Gap w h T a b U) : F w h a b U.card :=
  ⟨_,hu.span,hu.low,rfl⟩

end MathResearch.Nesting.Word.Intervals
