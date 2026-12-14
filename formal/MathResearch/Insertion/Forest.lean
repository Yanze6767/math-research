import MathResearch.Insertion.Return
import MathResearch.Insertion.Repeat

/-!
# Exact interval recurrence for the maximum number of retained letters
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h k a b c i j : ℕ} {w : Word n}
  {T U X Y : Finset (Fin n)} {x y z : Fin n}

theorem F.zero : F w 0 a b k ↔ k = 0 := by
  constructor
  · rintro ⟨X,_,hc,rfl⟩
    simp [clear_zero.mp hc]
  · rintro rfl
    exact ⟨∅, by simp [Span],empty_clear _ _,rfl⟩

theorem F.split (left : F w h a c i) (right : F w h c b j)
    (ac : a ≤ c) (cb : c ≤ b) : F w h a b (i+j) := by
  obtain ⟨X,hx,ex,rfl⟩ := left
  obtain ⟨Y,hy,ey,rfl⟩ := right
  obtain ⟨easy,card⟩ := ex.add ey hx hy le_rfl
  exact ⟨_,(hx.widen le_rfl cb).union (hy.widen ac le_rfl),easy,card⟩

theorem F.cut (hx : Span w a b X) (hc : Clear w h X) (cut : CutAt w c X) :
    ∃ i j, F w h a c i ∧ F w h c b j ∧ X.card = i+j := by
  obtain ⟨L,R,hl,hr,rfl⟩ := hx.split cut
  exact ⟨_,_,⟨_,hl,hc.subset subset_union_left,rfl⟩,
    ⟨_,hr,hc.subset subset_union_right,rfl⟩,card_union_of_disjoint (hl.apart hr le_rfl).disjoint⟩

private theorem first_cut (hr : Last w h T U) (hx : x ∈ T)
    (first : ∀ y ∈ T, w.l x ≤ w.l y) : CutAt w (w.l x) (T ∪ U) := by
  intro y hy
  rcases mem_union.mp hy with a | b
  · exact .inr (first _ a)
  · exact (hr.free _ b _ hx).1.imp_right Nat.le_of_lt

private theorem after_block (hx : x ∈ X) (hz : z ∈ X)
    (first : ∀ y ∈ T, w.l x ≤ w.l y)
    (hb : w.Block T X) (hy : y ∈ T) (ne : y ∉ X) :
    w.r z < w.l y := by
  have hxy : x ≠ y := by rintro rfl; contradiction
  have hle : w.l x < w.l y := lt_of_le_of_ne (first y hy) (mt (w.left_unique _ _) hxy)
  have hcont := (block_iff_literal.mp hb).2.2.2.2
  exact lt_of_le_of_ne
    (le_of_not_gt (fun hyz => ne (hcont x hx z hz y hy (.inl ⟨hle,hyz⟩))))
    (Ne.symm (w.separate y z))

private theorem last_cut (hr : Last w h T U) (hx : x ∈ X) (hz : z ∈ X)
    (first : ∀ y ∈ T, w.l x ≤ w.l y) (hb : w.Block T X)
    (last : ∀ y ∈ X, w.r y ≤ w.r z) : CutAt w (w.r z+1) (T ∪ U) := by
  intro y hy
  rcases mem_union.mp hy with a | b
  · by_cases h : y ∈ X
    · exact .inl (Nat.lt_succ_of_le (last y h))
    · exact .inr (after_block hx hz first hb a h)
  · have hp := (hr.free _ b _ (hb.2.1 hz)).2
    unfold Outside at hp
    omega

/-- If there is no place to split the interval, the top layer is a single
    repeat or return, and it occupies both exterior positions. -/
theorem whole (hr : Last w h T U) (hn : T.Nonempty) (hs : Span w a b (T ∪ U))
    (nosplit : ¬∃ c, a < c ∧ c < b ∧ CutAt w c (T ∪ U)) :
    ∃ x z, x ∈ T ∧ z ∈ T ∧ w.l x = a ∧ w.r z + 1 = b ∧ w.Uniform T := by
  obtain ⟨x,hx,first⟩ := exists_min_image T w.l hn
  have ht := hs.subset (show T ⊆ T ∪ U from subset_union_left)
  have left := ht _ hx
  have ox := w.ordered x
  have hl : w.l x = a := by
    by_contra hne
    exact nosplit ⟨_,by omega,by omega,first_cut hr hx first⟩
  have block := hr.top.block hx rfl
  have hxc : x ∈ w.cone T x := mem_cone.mpr (.inl rfl)
  obtain ⟨z,hz,last⟩ := exists_max_image _ w.r block.1
  have hz' := block.2.1 hz
  have right := ht _ hz'
  have oz := w.ordered z
  have endpos : w.r z + 1 = b := by
    by_contra hne
    exact nosplit ⟨_,by omega,by omega,last_cut hr hxc hz first block last⟩
  have eq : w.cone T x = T := by
    apply Subset.antisymm block.2.1
    intro y hy
    by_contra nh
    have := after_block hxc hz first block hy nh
    have := ht _ hy
    have := w.ordered y
    omega
  exact ⟨x,z,hx,hz',hl,endpos,eq ▸ block.2.2.1⟩

private theorem chain_of_whole (hx : x ∈ T) (hz : z ∈ T)
    (hs : Span w (w.l x) (w.r z+1) T)
    (cross : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → w.Cross i j) : Chain w x z T := by
  refine ⟨hx,hz,fun _ hi => (hs _ hi).1,?_,cross⟩
  intro y hy
  by_cases e : y = z
  · subst z; exact le_rfl
  have hr := (hs _ hy).2
  have ne := mt (w.right_unique _ _) e
  have hit := (cross _ hy _ hz e).1
  have := w.ordered z
  have := w.ordered y
  unfold Hits at hit
  omega

theorem forest_step :
    F w (h+1) a b k ↔ H w h a b k ∨
      (∃ c i j, a < c ∧ c < b ∧ F w (h+1) a c i ∧ F w (h+1) c b j ∧ k = i+j) ∨
      (∃ (x y : Fin n) (i j : ℕ), w.l x = a ∧ w.r y+1 = b ∧
        A w h x y i ∧ F w h (w.l y+1) (w.r x) j ∧ k = i+j) := by
  constructor
  · rintro ⟨X,hs,hc,rfl⟩
    by_cases cut : ∃ c, a < c ∧ c < b ∧ CutAt w c X
    · obtain ⟨c,ac,cb,cut⟩ := cut
      obtain ⟨i,j,hl,hr,he⟩ := F.cut hs hc cut
      exact .inr (.inl ⟨c,i,j,ac,cb,hl,hr,he⟩)
    obtain ⟨T,U,ht,rfl⟩ := hc.decompose
    have c₀ := card_union_of_disjoint ht.free.disjoint
    have st := hs.subset (show T ⊆ T ∪ U from subset_union_left)
    have hg : Gap w h T a b U := ⟨hs.subset subset_union_right,ht.low,ht.free⟩
    by_cases hn : T.Nonempty
    · obtain ⟨x,y,hx,hy,rfl,rfl,hu⟩ := whole ht hn hs cut
      rcases hu with hc | ret
      · obtain ⟨i,j,ha,hf,eq⟩ := (chain_of_whole hx hy st hc).decompose hg
        exact .inr (.inr ⟨x,y,i,j,rfl,rfl,ha,hf,c₀.trans eq⟩)
      · exact .inl ⟨_,_,st,ret,hg,c₀.symm⟩
    · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hn
      exact .inl ⟨_,_,st,by simp [he,Nested],hg,c₀.symm⟩
  · rintro (hh | ⟨c,i,j,ac,cb,h₁,h₂,rfl⟩ | ⟨x,y,i,j,rfl,rfl,ha,hf,rfl⟩)
    · exact h_to_f hh
    · exact h₁.split h₂ ac.le cb.le
    · exact ha.finish hf

end MathResearch.Nesting.Word.Intervals
