import MathResearch.Rigid.Arredondo
import MathResearch.Rigid.Euler
import MathResearch.Restrictions

/-!
# Closing the gap and numbering the positions

The auxiliary layouts may contain empty slots. For an ordered
layout we construct an ordinary double occurrence word using
exactly the positions 0 through 2n-1. Preserving the order of
visits preserves the bordered matrix for every mask.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {n : ℕ} (D : Disk (Fin n))

def Ordered : Prop := ∀ i, D.L i < D.R i

def used := (univ : Finset (Fin n × Bool)).image (fun p => D.pos p.1 p.2)

theorem used_card : (used D).card = 2*n := by
  unfold used
  rw [card_image_of_injective]
  · simp [Fintype.card_prod,mul_comm]
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    exact Prod.ext (D.distinct i a j b e).1 (D.distinct i a j b e).2

theorem used_mem (i : Fin n) (a : Bool) : D.pos i a ∈ used D :=
  mem_image.mpr ⟨(i,a),mem_univ _,rfl⟩

open Nesting

def compact (ord : Ordered D) : Word n where
  l i := Word.rank (used D) (D.L i)
  r i := Word.rank (used D) (D.R i)
  ordered i := Word.rank_strict (used_mem D i false) (ord i)
  bounded i := lt_of_lt_of_eq (Word.rank_lt_card (used_mem D i true)) (used_card D)
  left_unique i j e := (D.distinct i false j false
    (Word.rank_inj (used_mem D i false) (used_mem D j false) e)).1
  right_unique i j e := (D.distinct i true j true
    (Word.rank_inj (used_mem D i true) (used_mem D j true) e)).1
  separate i j e := Bool.false_ne_true (D.distinct i false j true
    (Word.rank_inj (used_mem D i false) (used_mem D j true) e)).2

/-- The two visits are at precisely the ordinary word positions.
The two rotations at a rigid vertex are defined by Rigid.Turn. -/
def layout (w : Word n) : Disk (Fin n) where
  slots := 2*n
  pos := Diagram.pos w
  bounds := Diagram.pos_lt w
  distinct i a j b := Diagram.pos_unique w i j a b

theorem compact_before (ord : Ordered D) (i j : Fin n) (a b : Bool) :
    before ((layout (compact D ord)).pos i a) ((layout (compact D ord)).pos j b) =
    before (D.pos i a) (D.pos j b) := by
  have pos (k : Fin n) (u : Bool) : (layout (compact D ord)).pos k u =
      Word.rank (used D) (D.pos k u) := by cases u <;> rfl
  rw [pos,pos]
  unfold before
  simp only [Word.rank_order (used_mem D i a) (used_mem D j b)]

theorem compact_form (ord : Ordered D) (s : Mask (Fin n)) :
    Form.matrix (layout (compact D ord)) s = Form.matrix D s := by
  let V := layout (compact D ord)
  have mm : V.matrix = D.matrix := by
    funext i j
    simp only [Disk.matrix,link,Disk.L,Disk.R,V,compact_before]
  have mk : Form.mark V = Form.mark D := by
    funext i j
    simp only [V,Form.mark,Disk.L,Disk.R,compact_before]
  change Form.matrix V s = _
  funext i j
  cases i <;> cases j <;>
    simp only [Form.base_diag,Form.base_row,Form.base_column,Form.core,Form.crossTerm,mk,mm]

theorem compact_gives (ord : Ordered D) (s : Mask (Fin n)) (g : ℕ) :
    Gives (layout (compact D ord)) s g ↔ Gives D s g := by
  have x := euler (layout (compact D ord)) s
  have y := euler D s
  rw [compact_form] at x
  unfold Gives
  omega

theorem compact_range (ord : Ordered D) (m : ℕ) :
    Consecutive (layout (compact D ord)) m ↔ Consecutive D m := by
  simp only [Consecutive,compact_gives]

theorem compact_equal (ord : Ordered D) (m : ℕ) :
    EqualSpectrum (layout (compact D ord)) m ↔ EqualSpectrum D m := by
  have freq (g : ℕ) : frequency (layout (compact D ord)) g = frequency D g := by
    unfold frequency
    congr 1
    ext s
    simp [compact_gives]
  simp only [EqualSpectrum,compact_range,Balanced,freq]

variable {D}

theorem Ordered.insert {x y len : ℕ} {xy : x < y} {yl : y < len} {le : D.slots ≤ len}
    {hx : Free D x} {hy : Free D y} (h : Ordered D) :
    Ordered (insertLabel D x y len xy yl le hx hy) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [Disk.L,Disk.R,insertLabel,xy]
  | succ i => simpa [Disk.L,Disk.R,insertLabel] using h i

theorem Ordered.pad (h : Ordered D) : Ordered (Rigid.pad D) := h.insert

theorem chain_ordered (m : ℕ) : Ordered (Gap.chain m).word := by
  induction m with
  | zero => intro i; exact (show 0 < 2 from by decide)
  | succ m ih =>
    simp only [Gap.chain,Gap.extend]
    apply Ordered.insert
    exact ih.insert

theorem ordered_witness {m : ℕ} (hm : 0 < m) (hn : 2*m+1 ≤ n) :
    ∃ (D : Disk (Fin n)) (τ : Mask (Fin n) → Mask (Fin n)), Ordered D ∧ Matched D m τ := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact ⟨_,_,chain_ordered (k+1),Gap.matched_chain k⟩
  | succ n _ ih =>
    obtain ⟨D,τ,o,h⟩ := ih
    exact ⟨_,_,o.pad,h.pad_more⟩

theorem ordered_zero (hn : 3 ≤ n) :
    ∃ D : Disk (Fin n), Ordered D ∧ Consecutive D 0 := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨Three.word,?_,three_range⟩
    intro i
    change i.val < i.val+3
    omega
  | succ n _ ih =>
    obtain ⟨D,o,h⟩ := ih
    exact ⟨_,o.pad,h.pad⟩

/-- Classification stated on double occurrence words of length 2n,
with an ordinary ordering of the two visits to each vertex. -/
theorem word_classification (hn : 0 < n) (m : ℕ) :
    (∃ w : Word n, EqualSpectrum (layout w) m) ↔ 0 < m ∧ 2*m+1 ≤ n := by
  constructor
  · rintro ⟨w,h⟩
    exact (equal_spectrum_iff hn m).mp ⟨_,h⟩
  · rintro ⟨a,b⟩
    obtain ⟨D,τ,ord,h⟩ := ordered_witness a b
    exact ⟨_,(compact_equal D ord m).mpr ⟨h.range,h.balanced (by simpa using hn)⟩⟩

theorem word_zero_case (hn : 3 ≤ n) :
    (∃ w : Word n, Consecutive (layout w) 0) ∧
      ¬ ∃ w : Word n, EqualSpectrum (layout w) 0 := by
  obtain ⟨D,ord,h⟩ := ordered_zero hn
  refine ⟨⟨_,(compact_range D ord 0).mpr h⟩, ?_⟩
  rw [word_classification (by omega)]
  simp

end MathResearch.Rigid
