import MathResearch.Insertion.Maxima

/-!
# An exact nesting index function from the three interval tables
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h a b k d : ℕ} {w : Word n} {f : Table}

/-- Reference recurrence. The C++ tabulation uses the unique mates of
    the two exterior positions to identify x and y without a scan. -/
def lastRepeat (w : Word n) (f : Table) (a b : ℕ) : ℕ :=
  univ.sup fun x => univ.sup fun y =>
    let v := repeatValue w f (w.l y+1) x y
    if w.l x = a ∧ w.r y + 1 = b ∧ 0 < v then v + f (w.l y+1) (w.r x) else 0

theorem lastRepeat_ok (hf : Exact w h f) (a b : ℕ) :
    Candidate (F w (h+1) a b) (lastRepeat w f a b) := by
  apply Candidate.sup
  intro x _
  apply Candidate.sup
  intro y _
  dsimp only
  split
  · rename_i good
    obtain ⟨rfl,rfl,hv⟩ := good
    have hb := repeat_best (x := x) (z := y) hf (Nat.lt_succ_self _)
    exact .inr ((hb.ok.resolve_left (Nat.ne_of_gt hv)).finish (hf.get _ _))
  · exact .inl rfl

theorem lastRepeat_bound {x y : Fin n} {i j : ℕ}
    (hf : Exact w h f) (ha : A w h x y i) (hm : F w h (w.l y+1) (w.r x) j) :
    i+j ≤ lastRepeat w f (w.l x) (w.r y+1) := by
  unfold lastRepeat
  apply le_trans _ (le_sup (mem_univ x))
  apply le_trans _ (le_sup (mem_univ y))
  have hb := (repeat_best (x := x) (z := y) hf (Nat.lt_succ_self _)).bound _ ha
  have hc := (hf _ _).bound _ hm
  dsimp only
  rw [if_pos ⟨rfl,rfl,ha.pos.trans_le hb⟩]
  exact Nat.add_le_add hb hc

def forestValue (w : Word n) (f : Table) : ℕ → Table
  | 0, _, _ => 0
  | d+1, a, b =>
    max (returnValue w f (b-a+1) a b)
      (max (lastRepeat w f a b)
        ((range b).sup fun c =>
          if a < c then forestValue w f d a c + forestValue w f d c b else 0))

theorem forest_best (hf : Exact w h f) (hd : b-a < d) :
    Best (F w (h+1) a b) (forestValue w f d a b) := by
  induction d generalizing a b with
  | zero => omega
  | succ d ih =>
    rw [forestValue]
    have hr := return_best (a := a) (b := b) hf (Nat.lt_succ_self _)
    constructor
    · apply Candidate.max
      · exact .inr (h_to_f (hr.exact (h_lower (empty_score _ _ _ _))))
      apply Candidate.max (lastRepeat_ok hf a b)
      apply Candidate.sup
      intro c hc
      have cb := mem_range.mp hc
      split
      · rename_i ac
        have hl := ih (a := a) (b := c) (by omega)
        have hu := ih (a := c) (b := b) (by omega)
        exact .inr ((hl.exact (empty_score _ _ _ _)).split
          (hu.exact (empty_score _ _ _ _)) ac.le cb.le)
      · exact .inl rfl
    · intro k hk
      rcases forest_step.mp hk with hh | ⟨c,i,j,ac,cb,hl,hu,rfl⟩ | ⟨x,y,i,j,rfl,rfl,ha,hm,rfl⟩
      · exact (hr.bound _ hh).trans (Nat.le_max_left _ _)
      · apply le_trans _ (Nat.le_max_right _ _)
        apply le_trans _ (Nat.le_max_right _ _)
        apply le_trans _ (le_sup (mem_range.mpr cb))
        have h₁ := (ih (a := a) (b := c) (by omega)).bound _ hl
        have h₂ := (ih (a := c) (b := b) (by omega)).bound _ hu
        rw [if_pos ac]
        omega
      · exact (lastRepeat_bound hf ha hm).trans
          ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))

def table (w : Word n) : ℕ → Table
  | 0, _, _ => 0
  | h+1, a, b => forestValue w (table w h) (b-a+1) a b

theorem table_exact (w : Word n) (h : ℕ) : Exact w h (table w h) := by
  induction h with
  | zero =>
    intro a b
    exact ⟨.inl rfl, fun _ hk => Nat.le_of_eq (F.zero.mp hk)⟩
  | succ h ih =>
    intro a b
    exact forest_best ih (Nat.lt_succ_self _)

def saving (w : Word n) :=
  (range (n+1)).sup fun h => table w h 0 (2*n) - h

def index (w : Word n) := n - saving w

theorem saving_exact (hw : w.HasIndex k) : saving w + k = n := by
  have hk := hw.le_size
  have hi : saving w ≤ n - k := by
    apply Finset.sup_le
    intro h _
    obtain ⟨X,_,⟨t,ht⟩,he⟩ := (table_exact w h).get 0 (2*n)
    have := hw.lower ht
    omega
  obtain ⟨X,h,t,ht,he⟩ := hw.optimal
  have lim : X.card ≤ n := by simpa using card_le_univ X
  have hs : Span w 0 (2*n) X := fun x _ => ⟨Nat.zero_le _, w.bounded x⟩
  have low := (table_exact w h 0 (2*n)).bound _ ⟨X,hs,⟨t,ht⟩,rfl⟩
  have le : table w h 0 (2*n) - h ≤ saving w :=
    le_sup (f := fun c => table w c 0 (2*n) - c) (mem_range.mpr (by omega))
  omega

/-- The exact minimum number of operations in the original definition. -/
theorem index_correct (w : Word n) : w.HasIndex (index w) := by
  obtain ⟨k,hk⟩ := w.has_index
  have := saving_exact hk
  rw [index,show n - saving w = k by omega]
  exact hk

end MathResearch.Nesting.Word.Intervals
