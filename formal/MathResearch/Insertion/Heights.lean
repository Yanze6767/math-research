import MathResearch.Insertion.Timing
import MathResearch.Packing

/-!
# Decomposing a timing into the final round and all earlier rounds
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h k : ℕ} {w : Word n}
  {X Y T U : Finset (Fin n)} {x y z : Fin n}

def Clear (w : Word n) (h : ℕ) (X : Finset (Fin n)) := ∃ t, w.Timing X h t

def Row (w : Word n) (T : Finset (Fin n)) := w.Timing T 1 (fun _ => 0)

def Outside (w : Word n) (p : ℕ) (y : Fin n) := w.r y < p ∨ p < w.l y

/-- An earlier letter cannot straddle either endpoint of a later one. -/
def Free (w : Word n) (T U : Finset (Fin n)) :=
  ∀ y ∈ U, ∀ x ∈ T, Outside w (w.l x) y ∧ Outside w (w.r x) y

structure Last (w : Word n) (h : ℕ) (T U : Finset (Fin n)) : Prop where
  top : Row w T
  low : Clear w h U
  free : Free w T U

theorem empty_clear (w : Word n) (h : ℕ) : Clear w h ∅ := by
  refine ⟨fun _ => 0, ?_⟩
  constructor <;> simp

theorem clear_zero : Clear w 0 X ↔ X = ∅ := by
  constructor
  · rintro ⟨t,ht⟩
    exact eq_empty_iff_forall_notMem.mpr fun x hx => (Nat.not_lt_zero _) (ht.bound _ hx)
  · rintro rfl
    exact empty_clear _ _

theorem Clear.subset (hc : Clear w h X) (sub : Y ⊆ X) : Clear w h Y := by
  obtain ⟨t,ht⟩ := hc
  exact ⟨t,ht.shrink sub fun y hy => ht.bound y (sub hy)⟩

theorem Clear.mono (hc : Clear w h X) (le : h ≤ k) : Clear w k X := by
  obtain ⟨t,ht⟩ := hc
  exact ⟨t,ht.shrink Subset.rfl fun y hy => (ht.bound _ hy).trans_le le⟩

theorem row_of_uniform (hu : w.Uniform T) : Row w T := by
  have hs : w.Schedule T 1 (fun _ => 0) :=
    ⟨by simp,by simp,fun x hx => ⟨T,hu,hx,fun _ h _ _ => h⟩⟩
  exact hs.timing

theorem Free.disjoint (hf : Free w T U) : Disjoint T U := by
  apply disjoint_left.mpr
  intro x hx hy
  have := w.ordered x
  have hd := (hf _ hy _ hx).1
  unfold Outside at hd
  omega

theorem Free.no_hit (hf : Free w T U) (hy : y ∈ U) (hx : x ∈ T) : ¬ w.Hits y x := by
  have hd := hf _ hy _ hx
  unfold Outside at hd
  unfold Hits
  omega

theorem free_of_no_hit (hd : Disjoint T U) (hn : ∀ y ∈ U, ∀ x ∈ T, ¬w.Hits y x) :
    Free w T U := by
  intro y hy x hx
  have he : x ≠ y := by rintro rfl; exact disjoint_left.mp hd hx hy
  have hl := mt (w.left_unique x y) he
  have hr := mt (w.right_unique x y) he
  have := w.separate x y
  have := w.separate y x
  have hh := hn _ hy _ hx
  unfold Outside
  unfold Hits at hh
  omega

theorem Free.shrink {V : Finset (Fin n)} (hf : Free w T U)
    (h : X ⊆ T) (k : V ⊆ U) : Free w X V :=
  fun y hy x hx => hf y (k hy) x (h hx)

theorem Clear.decompose (hc : Clear w (h+1) X) :
    ∃ T U, Last w h T U ∧ X = T ∪ U := by
  obtain ⟨t,ht⟩ := hc
  let T := X.filter fun x => t x = 0
  let U := X.filter fun x => t x ≠ 0
  have top : Row w T := by
    refine ⟨by simp,by simp,?_⟩
    intro x hx y hy z hz ne xy xz _ _
    obtain ⟨hx',ex⟩ := mem_filter.mp hx
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    obtain ⟨hz',ez⟩ := mem_filter.mp hz
    exact ht.triple x hx' y hy' z hz' ne xy xz (ex.trans ey.symm) (ex.trans ez.symm)
  have low : Clear w h U := by
    refine ⟨fun x => t x - 1,?_⟩
    constructor
    · intro x hx
      obtain ⟨hx',ex⟩ := mem_filter.mp hx
      have := ht.bound _ hx'
      omega
    · intro x hx y hy xy
      exact Nat.sub_le_sub_right (ht.order x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy) _
    · intro x hx y hy z hz ne xy xz ey ez
      obtain ⟨hx',px⟩ := mem_filter.mp hx
      obtain ⟨hy',py⟩ := mem_filter.mp hy
      obtain ⟨hz',pz⟩ := mem_filter.mp hz
      exact ht.triple x hx' y hy' z hz' ne xy xz (by omega) (by omega)
  have hf : Free w T U := by
    apply free_of_no_hit
    · exact disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
    · intro y hy x hx hit
      obtain ⟨hx',ex⟩ := mem_filter.mp hx
      obtain ⟨hy',py⟩ := mem_filter.mp hy
      have := ht.order _ hy' _ hx' hit
      omega
  refine ⟨T,U,⟨top,low,hf⟩,?_⟩
  ext x
  simp [T,U]
  tauto

theorem Last.build (hr : Last w h T U) : Clear w (h+1) (T ∪ U) := by
  obtain ⟨t,ht⟩ := hr.low
  let s := fun x => if x ∈ T then 0 else t x + 1
  have left : ∀ x ∈ T, s x = 0 := fun x hx => if_pos hx
  have right : ∀ x ∈ U, s x = t x + 1 :=
    fun x hx => if_neg (fun h => disjoint_left.mp hr.free.disjoint h hx)
  have at_zero : ∀ x ∈ T ∪ U, s x = 0 → x ∈ T := by
    intro x hx e
    rcases mem_union.mp hx with h | h
    · exact h
    · rw [right _ h] at e
      contradiction
  have at_pos : ∀ x ∈ T ∪ U, 0 < s x → x ∈ U := by
    intro x hx e
    rcases mem_union.mp hx with h | h
    · rw [left _ h] at e
      contradiction
    · exact h
  refine ⟨s,?_⟩
  constructor
  · intro x hx
    rcases mem_union.mp hx with h | h
    · simp [left _ h]
    · rw [right _ h]
      exact Nat.succ_lt_succ (ht.bound _ h)
  · intro x hx y hy xy
    rcases mem_union.mp hx with h | h
    · simp [left _ h]
    rcases mem_union.mp hy with k | k
    · exact False.elim (hr.free.no_hit h k xy)
    rw [right _ h, right _ k]
    exact Nat.succ_le_succ (ht.order _ h _ k xy)
  · intro x hx y hy z hz ne xy xz ey ez
    by_cases a : s x = 0
    · exact hr.top.triple x (at_zero x hx a) y (at_zero y hy (ey.symm.trans a))
        z (at_zero z hz (ez.symm.trans a)) ne xy xz rfl rfl
    · have xU := at_pos x hx (by omega)
      have yU := at_pos y hy (by omega)
      have zU := at_pos z hz (by omega)
      rw [right _ xU, right _ yU] at ey
      rw [right _ xU, right _ zU] at ez
      exact ht.triple _ xU _ yU _ zU ne xy xz (by omega) (by omega)

end MathResearch.Nesting.Word.Intervals
