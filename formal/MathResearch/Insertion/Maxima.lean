import MathResearch.Insertion.Forest

/-!
# Numerical versions of the return and repeat recurrences
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
variable {n h a b k v u d : ℕ} {w : Word n} {x y z : Fin n}

abbrev Table := ℕ → ℕ → ℕ

/-- A value of zero is also used for a repeat with impossible exterior labels. -/
def Candidate (P : ℕ → Prop) (v : ℕ) := v = 0 ∨ P v

structure Best (P : ℕ → Prop) (v : ℕ) : Prop where
  ok : Candidate P v
  bound : ∀ k, P k → k ≤ v

theorem Best.exact {P : ℕ → Prop} (h : Best P v) (hz : P 0) : P v :=
  h.ok.elim (fun e => e.symm ▸ hz) id

theorem Candidate.max {P : ℕ → Prop} (ha : Candidate P u) (hb : Candidate P v) :
    Candidate P (max u v) := by
  rw [Nat.max_def]
  split <;> assumption

theorem Candidate.sup {ι : Type} {P : ℕ → Prop} {s : Finset ι} {f : ι → ℕ}
    (h : ∀ i ∈ s, Candidate P (f i)) : Candidate P (s.sup f) := by
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_sup s ne f
    rw [he]
    exact h i hi
  · rw [not_nonempty_iff_eq_empty.mp ne,sup_empty]
    exact .inl rfl

def Exact (w : Word n) (h : ℕ) (f : Table) := ∀ a b, Best (F w h a b) (f a b)

variable {f : Table}

theorem empty_score (w : Word n) (h a b : ℕ) : F w h a b 0 :=
  ⟨∅, by simp [Span],empty_clear _ _,rfl⟩

theorem Exact.get (hf : Exact w h f) (a b : ℕ) : F w h a b (f a b) :=
  (hf a b).exact (empty_score _ _ _ _)

theorem A.pos (ha : A w h x y k) : 0 < k := by
  obtain ⟨T,U,V,hc,_,_,rfl⟩ := ha
  have := card_pos.mpr (show T.Nonempty from ⟨_,hc.fst⟩)
  omega

instance (w : Word n) (x y z : Fin n) : Decidable (Follows w x y z) := by
  unfold Follows
  infer_instance

/-- The first parameter after the previous table is recursion fuel.
    It suffices to use one plus the last left endpoint. -/
def repeatValue (w : Word n) (f : Table) : ℕ → Fin n → Fin n → ℕ
  | 0, _, _ => 0
  | d+1, x, z =>
    max (if x = z then 1 else 0) (univ.sup fun y =>
      let m := repeatValue w f d x y
      if Follows w x y z ∧ 0 < m
      then m+1+f (w.l y+1) (w.l z)+f (w.r y+1) (w.r z)
      else 0)

theorem repeat_best (hf : Exact w h f) (hd : w.l z < d) :
    Best (A w h x z) (repeatValue w f d x z) := by
  induction d generalizing z with
  | zero => omega
  | succ d ih =>
    rw [repeatValue]
    constructor
    · apply Candidate.max
      · split
        · rename_i he
          subst z
          exact .inr (A.base _ _ _)
        · exact .inl rfl
      · apply Candidate.sup
        intro y _
        dsimp only
        split
        · rename_i yes
          have he := yes.1.1
          have hy := ih (z := y) (by omega)
          exact .inr ((hy.ok.resolve_left (Nat.ne_of_gt yes.2)).grow yes.1
            (hf.get _ _) (hf.get _ _))
        · exact .inl rfl
    · intro k hk
      rcases repeat_step.mp hk with ⟨rfl,rfl⟩ | ⟨y,i,j,l,hy,ha,hl,hr,rfl⟩
      · simp
      · apply le_trans _ (Nat.le_max_right _ _)
        apply le_trans _ (le_sup (mem_univ y))
        have he := hy.1
        have h₁ := (ih (z := y) (by omega)).bound _ ha
        have h₂ := (hf _ _).bound _ hl
        have h₃ := (hf _ _).bound _ hr
        dsimp only
        rw [if_pos ⟨hy,ha.pos.trans_le h₁⟩]
        omega

def returnValue (w : Word n) (f : Table) : ℕ → Table
  | 0, _, _ => 0
  | d+1, a, b =>
    max (f a b) (univ.sup fun x =>
      if a ≤ w.l x ∧ w.r x < b
      then f a (w.l x)+1+returnValue w f d (w.l x+1) (w.r x)+f (w.r x+1) b
      else 0)

theorem return_best (hf : Exact w h f) (hd : b-a < d) :
    Best (H w h a b) (returnValue w f d a b) := by
  induction d generalizing a b with
  | zero => omega
  | succ d ih =>
    rw [returnValue]
    constructor
    · apply Candidate.max
      · exact .inr (h_lower (hf.get _ _))
      apply Candidate.sup
      intro x _
      split
      · rename_i yes
        have := w.ordered x
        have h₁ := ih (a := w.l x+1) (b := w.r x) (by omega)
        exact .inr (return_step.mpr (.inr ⟨x,_,_,_,yes.1,yes.2,hf.get _ _,
          h₁.exact (h_lower (empty_score _ _ _ _)),hf.get _ _,rfl⟩))
      · exact .inl rfl
    · intro k hk
      rcases return_step.mp hk with h₁ | ⟨x,i,j,l,ha,hb,hl,hm,hr,rfl⟩
      · exact ((hf _ _).bound _ h₁).trans (Nat.le_max_left _ _)
      · apply le_trans _ (Nat.le_max_right _ _)
        apply le_trans _ (le_sup (mem_univ x))
        have := w.ordered x
        have h₁ := (hf _ _).bound _ hl
        have h₂ := (ih (a := w.l x+1) (b := w.r x) (by omega)).bound _ hm
        have h₃ := (hf _ _).bound _ hr
        rw [if_pos ⟨ha,hb⟩]
        omega

end MathResearch.Nesting.Word.Intervals
