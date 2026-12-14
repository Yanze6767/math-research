import MathResearch.Insertion.Chain

/-!
# The two half-intervals of a repeat can be extended independently
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h k i j l : ℕ} {w : Word n}
  {T U V L R : Finset (Fin n)} {x y z : Fin n}

theorem Gap.extend {a b c : ℕ} (ha : a ≤ b+1) (hc : b ≤ c)
    (hu : Gap w h T a b U) (hv : Span w (b+1) c V) (he : Clear w h V)
    (h₁ : ∀ u ∈ U, Outside w (w.l z) u ∧ Outside w (w.r z) u)
    (h₂ : Free w (insert z T) V) :
    Gap w h (insert z T) a c (U ∪ V) ∧ (U ∪ V).card = U.card + V.card := by
  obtain ⟨easy,eq⟩ := hu.low.add he hu.span hv (by omega)
  refine ⟨⟨(hu.span.widen le_rfl hc).union (hv.widen ha le_rfl),easy,?_⟩,eq⟩
  intro u hU t ht
  rcases mem_union.mp hU with a | b
  · rcases mem_insert.mp ht with rfl | ht
    · exact h₁ _ a
    · exact hu.free _ a _ ht
  · exact h₂ _ b _ ht

theorem A.grow (ha : A w h x y i) (hf : Follows w x y z)
    (hl : F w h (w.l y+1) (w.l z) j) (hr : F w h (w.r y+1) (w.r z) l) :
    A w h x z (i+1+j+l) := by
  obtain ⟨T,U,V,hc,h₁,h₂,rfl⟩ := ha
  obtain ⟨L,sl,el,rfl⟩ := hl
  obtain ⟨R,sr,er,rfl⟩ := hr
  have ext := hc.append hf
  unfold Follows at hf
  have bound := hc.bounds hc.lst
  have hn : z ∉ T := fun hz => (Nat.not_le_of_lt hf.1) (hc.hi _ hz)
  have le : w.r x ≤ w.r y := bound.2.2.1
  have hx := w.ordered x
  have hy := w.ordered y
  have hz := w.ordered z
  have left : Gap w h (insert z T) (w.l x+1) (w.l z) (U ∪ L) ∧
      (U ∪ L).card = U.card + L.card := by
    apply Gap.extend (by omega) (by omega) h₁ sl el
    · intro u hu
      have := h₁.span _ hu
      unfold Outside
      omega
    · intro u hu t ht
      have := sl _ hu
      unfold Outside
      rcases mem_insert.mp ht with e | ht
      · subst t; omega
      have := hc.bounds ht
      omega
  have right : Gap w h (insert z T) (w.r x+1) (w.r z) (V ∪ R) ∧
      (V ∪ R).card = V.card + R.card := by
    apply Gap.extend (by omega) (by omega) h₂ sr er
    · intro u hu
      have := h₂.span _ hu
      unfold Outside
      omega
    · intro u hu t ht
      have := sr _ hu
      unfold Outside
      rcases mem_insert.mp ht with e | ht
      · subst t; omega
      have := hc.bounds ht
      omega
  exact ⟨_,_,_,ext,left.1,right.1,by rw [card_insert_of_notMem hn,left.2,right.2]; omega⟩

theorem repeat_step :
    A w h x z k ↔ (x = z ∧ k = 1) ∨
      ∃ (y : Fin n) (i j l : ℕ), Follows w x y z ∧ A w h x y i ∧
        F w h (w.l y+1) (w.l z) j ∧ F w h (w.r y+1) (w.r z) l ∧
        k = i+1+j+l := by
  constructor
  · intro ha
    by_cases he : x = z
    · subst z; exact .inl ⟨rfl,ha.same⟩
    exact .inr (ha.last he)
  · rintro (⟨rfl,rfl⟩ | ⟨y,i,j,l,hf,ha,hl,hr,rfl⟩)
    · exact A.base _ _ _
    · exact ha.grow hf hl hr

/-- Add the independent middle gap, between the two halves. -/
theorem A.finish (ha : A w h x y i) (hm : F w h (w.l y+1) (w.r x) j) :
    F w (h+1) (w.l x) (w.r y+1) (i+j) := by
  obtain ⟨T,U,V,hc,h₁,h₂,rfl⟩ := ha
  obtain ⟨M,sm,em,rfl⟩ := hm
  have mid := hc.middle
  have lo := hc.bounds hc.lst
  have hx := w.ordered x
  have hy := w.ordered y
  have sl : Span w (w.l x) (w.r x) (U ∪ M) :=
    (h₁.span.widen (by omega) (by omega)).union (sm.widen (by omega) le_rfl)
  have ss : Span w (w.l x) (w.r y+1) (U ∪ M ∪ V) :=
    (sl.widen le_rfl (by omega)).union (h₂.span.widen (by omega) (by omega))
  have top : Span w (w.l x) (w.r y+1) T := by
    intro u hu
    have := hc.bounds hu
    omega
  have free : Free w T (U ∪ M ∪ V) := by
    intro u hu t ht
    simp only [mem_union] at hu
    rcases hu with (a | b) | c
    · exact h₁.free _ a _ ht
    · have := sm _ b
      have := hc.bounds ht
      unfold Outside
      omega
    · exact h₂.free _ c _ ht
  obtain ⟨e₁,c₁⟩ := h₁.low.add em h₁.span sm (by omega)
  obtain ⟨e₂,c₂⟩ := e₁.add h₂.low sl h₂.span (by omega)
  have last : Last w h T (U ∪ M ∪ V) := ⟨row_of_uniform (.inl hc.cross),e₂,free⟩
  exact ⟨_,top.union ss,last.build,by rw [card_union_of_disjoint free.disjoint]; omega⟩

theorem Chain.decompose (hc : Chain w x y T)
    (hg : Gap w h T (w.l x) (w.r y+1) U) :
    ∃ i j, A w h x y i ∧ F w h (w.l y+1) (w.r x) j ∧ T.card + U.card = i+j := by
  obtain ⟨X,W,hX,hW,_,ex⟩ := hg.cut_left hc.fst
  obtain ⟨L,Z,hL,hZ,_,el⟩ := hW.cut_left hc.lst
  obtain ⟨M,R',hM,hR',_,em⟩ := hZ.cut_right hc.fst
  obtain ⟨R,Y,hR,hY,_,er⟩ := hR'.cut_right hc.lst
  have hx : X = ∅ := hX.span.empty le_rfl
  have hy : Y = ∅ := hY.span.empty le_rfl
  rw [hx,card_empty] at ex
  rw [hy,card_empty] at er
  exact ⟨_,_,⟨_,_,_,hc,hL,hR,rfl⟩,hM.score,by omega⟩

end MathResearch.Nesting.Word.Intervals
