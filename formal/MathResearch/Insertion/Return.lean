import MathResearch.Insertion.Regions

/-!
# Recurrence for a return with earlier words in its gaps
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h k a b : ℕ} {w : Word n}
  {T V U X Y Z : Finset (Fin n)} {x y z : Fin n}

def Nested (w : Word n) (T : Finset (Fin n)) :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → w.Contains x y ∨ w.Contains y x

def H (w : Word n) (h a b k : ℕ) :=
  ∃ T U, Span w a b T ∧ Nested w T ∧ Gap w h T a b U ∧ T.card + U.card = k

theorem h_lower (hf : F w h a b k) : H w h a b k := by
  obtain ⟨X,hs,hc,he⟩ := hf
  exact ⟨∅,X,by simp [Span],by simp [Nested],⟨hs,hc,by simp [Free]⟩,by simpa⟩

theorem h_to_f (hh : H w h a b k) : F w (h+1) a b k := by
  obtain ⟨T,U,ht,hn,hg,he⟩ := hh
  have hr : Last w h T U := ⟨row_of_uniform (Or.inr hn),hg.low,hg.free⟩
  exact ⟨T ∪ U,ht.union hg.span,hr.build,by rwa [card_union_of_disjoint hg.free.disjoint]⟩

theorem Nested.inner (hT : Nested w T) (hx : x ∈ T)
    (first : ∀ y ∈ T, w.l x ≤ w.l y) : Span w (w.l x+1) (w.r x) (T.erase x) := by
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have := first _ hy
  rcases hT x hx y hy (Ne.symm hne) with xy | yx <;>
    unfold Contains at * <;> omega

theorem Nested.wrap (hn : Nested w T) (hs : Span w (w.l x+1) (w.r x) T) :
    Nested w (insert x T) := by
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl | ha <;> rcases mem_insert.mp hj with rfl | hb
  · contradiction
  · exact .inl (hs _ hb)
  · exact .inr (hs _ ha)
  · exact hn _ ha _ hb ne

private theorem wrap_gap (ht : Span w (w.l x+1) (w.r x) T)
    (h₁ : a ≤ w.l x) (h₂ : w.r x < b)
    (hl : Span w a (w.l x) X) (hc : Clear w h X)
    (hg : Gap w h T (w.l x+1) (w.r x) U)
    (hr : Span w (w.r x+1) b Y) (hd : Clear w h Y) :
    Gap w h (insert x T) a b (X ∪ U ∪ Y) ∧
    (X ∪ U ∪ Y).card = X.card + U.card + Y.card := by
  have hx := w.ordered x
  have line : Span w a (w.r x) (X ∪ U) :=
    (hl.widen le_rfl hx.le).union (hg.span.widen (by omega) le_rfl)
  obtain ⟨h₃,c₃⟩ := hc.add hg.low hl hg.span (by omega)
  obtain ⟨h₄,c₄⟩ := h₃.add hd line hr (by omega)
  have seg : Span w a b (X ∪ U ∪ Y) :=
    (line.widen le_rfl h₂.le).union (hr.widen (by omega) le_rfl)
  refine ⟨⟨seg,h₄,?_⟩,by omega⟩
  intro u hu z hz
  have hu' := w.ordered u
  have hz' := w.ordered z
  rcases mem_insert.mp hz with e | zT
  · subst z
    rcases mem_union.mp hu with hl' | hy
    · rcases mem_union.mp hl' with ha | hb
      · have := hl _ ha
        unfold Outside
        omega
      · have := hg.span _ hb
        unfold Outside
        omega
    · have := hr _ hy
      unfold Outside
      omega
  · have := ht _ zT
    simp only [mem_union] at hu
    rcases hu with (ha | hb) | hy
    · have := hl _ ha
      unfold Outside
      omega
    · exact hg.free _ hb _ zT
    · have := hr _ hy
      unfold Outside
      omega

/-- The old letter x is the outermost member of this return.
    The middle child may have no last-round letters. -/
theorem return_step :
    H w h a b k ↔ F w h a b k ∨
      ∃ (x : Fin n) (i j l : ℕ), a ≤ w.l x ∧ w.r x < b ∧
        F w h a (w.l x) i ∧ H w h (w.l x+1) (w.r x) j ∧
        F w h (w.r x+1) b l ∧ k = i+1+j+l := by
  constructor
  · rintro ⟨T,U,ht,hn,hg,he⟩
    by_cases ne : T.Nonempty
    · right
      obtain ⟨x,hx,first⟩ := exists_min_image T w.l ne
      have inside := hn.inner hx first
      obtain ⟨X,V,hX,hV,_,c₁⟩ := hg.cut_left hx
      obtain ⟨M,Y,hM,hY,_,c₂⟩ := hV.cut_right hx
      have sm : Nested w (T.erase x) :=
        fun i hi j hj => hn _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2
      have sub : Gap w h (T.erase x) (w.l x+1) (w.r x) M :=
        ⟨hM.span,hM.low,hM.free.shrink (erase_subset _ _) Subset.rfl⟩
      have c₃ := card_erase_of_mem hx
      have pos := card_pos.mpr ne
      exact ⟨x,_,(T.erase x).card+M.card,_,(ht _ hx).1,(ht _ hx).2,hX.score,
        ⟨_,_,inside,sm,sub,rfl⟩,hY.score,by omega⟩
    · left
      rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.zero_add] at he
      exact he ▸ hg.score
  · rintro (hf | ⟨x,i,j,l,h₁,h₂,⟨X,hl,hc,rfl⟩,⟨T,M,ht,hn,hg,rfl⟩,⟨Y,hr,hd,rfl⟩,rfl⟩)
    · exact h_lower hf
    obtain ⟨gap,card⟩ := wrap_gap ht h₁ h₂ hl hc hg hr hd
    have hne : x ∉ T := by
      intro hx
      have := ht _ hx
      omega
    have seg : Span w a b (insert x T) := by
      intro z hz
      rcases mem_insert.mp hz with e | hz
      · subst z; exact ⟨h₁,h₂⟩
      · exact ht.widen (i := a) (j := b) (by omega) h₂.le z hz
    exact ⟨_,_,seg,hn.wrap ht,gap,by rw [card_insert_of_notMem hne]; omega⟩

end MathResearch.Nesting.Word.Intervals
