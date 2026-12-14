import MathResearch.Rigid.Pairing

/-!
# Appending adjacent pairs

The two rotations of a fresh adjacent pair both leave the old
signals unchanged and add one free bit. This is the boundary proof
of Arredondo (2014), Corollary 4.3, in coloring coordinates.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {n m : ℕ} (D : Disk (Fin n))

def pad := insertLabel D D.slots (D.slots+1) (D.slots+2)
  (by omega) (by omega) (by omega) (free_late _ le_rfl) (free_late _ (by omega))

def loopSignal (t : Bool) (a : Signal) (x : Bit) : Signal :=
  if t then (a.2,x) else (x,a.1)

def loopBit (t : Bool) (b : Signal) := if t then b.2 else b.1

theorem loop_rule : ∀ (t : Bool) (a b c : Signal),
    Turn t a b b c ↔ c = a ∧ b = loopSignal t a (loopBit t b) := by
  unfold Turn
  decide +kernel

theorem pad_valid (s : Mask (Fin (n+1))) (f : Trace) :
    Valid (pad D) s f ↔ Valid D (rest s) (trim f D.slots) ∧
      f (D.slots+1) = loopSignal (s 0) (f D.slots) (loopBit (s 0) (f (D.slots+1))) ∧
      ∀ k, D.slots+2 ≤ k → f k = f D.slots := by
  have free (k : ℕ) : Free (pad D) k ↔
      D.slots ≠ k ∧ D.slots+1 ≠ k ∧ Free D k := insert_free k
  have turns : Visits (pad D) s f ↔
      Turn (s 0) (f D.slots) (f (D.slots+1)) (f (D.slots+1)) (f (D.slots+2)) ∧
      Visits D (rest s) f := insert_visits _ _
  rw [loop_rule] at turns
  constructor
  · intro v
    obtain ⟨⟨e,t⟩,w⟩ := turns.mp v.visits
    refine ⟨⟨visits_eq w (fun k h => trim_le _ h),?_,?_⟩,t,?_⟩
    · intro k no
      by_cases h : k < D.slots
      · rw [trim_le f h,trim_le f h.le]
        exact v.straight k ((free k).mpr ⟨h.ne.symm,by omega,no⟩)
      · simp only [trim,min_eq_right (show D.slots ≤ k+1 by omega),
          min_eq_right (show D.slots ≤ k by omega)]
    · rw [trim_le _ le_rfl,trim_le _ (Nat.zero_le _),← e]
      exact v.close
    · intro k le
      induction k,le using Nat.le_induction with
      | base => exact e
      | succ k le ih =>
        exact (v.straight k (free_late (pad D) le)).trans ih
  · rintro ⟨v,t,h⟩
    refine ⟨turns.mpr ⟨⟨h _ le_rfl,t⟩,visits_eq v.visits (fun k l => (trim_le _ l).symm)⟩,
      ?_,?_⟩
    · intro k hk
      obtain ⟨a,b,c⟩ := (free _).mp hk
      by_cases l : k < D.slots
      · simpa only [trim_le _ l,trim_le _ l.le] using v.straight k c
      · exact (h _ (by omega)).trans (h _ (by omega)).symm
    · change f (D.slots+2) = _
      rw [h _ le_rfl]
      simpa [trim] using v.close

def extract (s : Mask (Fin (n+1))) (f : Colorings (pad D) s) :
    Colorings D (rest s) × Bit :=
  (⟨_,((pad_valid D s _).mp f.property).1⟩,loopBit (s 0) (f.val (D.slots+1)))

theorem pad_count (s : Mask (Fin (n+1))) :
    boundaries (pad D) s = boundaries D (rest s) + 1 := by
  have inj : Function.Injective (extract D s) := by
    rintro ⟨f,v⟩ ⟨g,w⟩ e
    have old : trim f D.slots = trim g D.slots := congrArg (fun p => p.1.val) e
    have bitEq : loopBit (s 0) (f (D.slots+1)) = loopBit (s 0) (g (D.slots+1)) :=
      congrArg Prod.snd e
    obtain ⟨_,fv,fe⟩ := (pad_valid _ _ _).mp v
    obtain ⟨_,gv,ge⟩ := (pad_valid _ _ _).mp w
    have same : f D.slots = g D.slots := by simpa [trim] using congrFun old D.slots
    apply Subtype.ext
    funext k
    change f k = g k
    by_cases u : k ≤ D.slots
    · simpa only [trim_le _ u] using congrFun old k
    by_cases p : k = D.slots+1
    · subst k; rw [fv,gv,bitEq,same]
    exact (fe k (by omega)).trans (same.trans (ge k (by omega)).symm)
  have surj : Function.Surjective (extract D s) := by
    rintro ⟨⟨f,v⟩,x⟩
    let y := loopSignal (s 0) (f D.slots) x
    let g : Trace := fun k => if k = D.slots+1 then y else f k
    have later (k : ℕ) (h : D.slots ≤ k) : f k = f D.slots := by
      induction k,h using Nat.le_induction with
      | base => rfl
      | succ k l ih => exact (v.straight _ (free_late _ l)).trans ih
    have small : trim g D.slots = f := by
      funext k
      have ne : min k D.slots ≠ D.slots+1 := by omega
      simp only [trim,g,if_neg ne]
      rcases le_total k D.slots with l | l
      · rw [min_eq_left l]
      · rw [min_eq_right l,later k l]
    have bitEq : loopBit (s 0) (g (D.slots+1)) = x := by
      cases u : s 0 <;> simp [loopBit,g,y,loopSignal,u]
    have valid : Valid (pad D) s g := by
      apply (pad_valid _ _ _).mpr
      rw [small,bitEq]
      refine ⟨v,?_,?_⟩
      · simp [g,y]
      · intro k k2
        simp [g,show k ≠ D.slots+1 by omega,later k (by omega)]
    exact ⟨⟨g,valid⟩,Prod.ext (Subtype.ext small) bitEq⟩
  have e := Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)
  rw [Nat.card_prod,color_count,color_count,Nat.card_eq_fintype_card,ZMod.card,← pow_succ] at e
  simpa only [Nat.log_pow (by decide : 1 < 2)] using congrArg (Nat.log 2) e

@[simp] theorem gives_pad (s : Mask (Fin (n+1))) (g : ℕ) :
    Gives (pad D) s g ↔ Gives D (rest s) g := by
  simp only [Gives,Fintype.card_fin,pad_count]
  omega

def keep (τ : Mask (Fin n) → Mask (Fin n)) (s : Mask (Fin (n+1))) : Mask (Fin (n+1)) :=
  Fin.cons (α := fun _ => Bool) (s 0) (τ (rest s))

@[simp] theorem rest_keep (τ : Mask (Fin n) → Mask (Fin n)) (s : Mask (Fin (n+1))) :
    rest (keep τ s) = τ (rest s) := by
  funext i
  simp only [rest,keep,Fin.cons_succ]

variable {D}

theorem Matched.pad_more {τ : Mask (Fin n) → Mask (Fin n)} (h : Matched D m τ) :
    Matched (pad D) m (keep τ) := by
  constructor
  · intro s
    funext i
    cases i using Fin.cases with
    | zero => simp [keep]
    | succ i =>
      change rest (keep τ (keep τ s)) i = rest s i
      rw [rest_keep,rest_keep,h.inv _]
  · intro s
    simpa only [gives_pad,rest_keep] using h.pair (rest s)

theorem all_sizes (hm : 0 < m) (hn : 2*m+1 ≤ n) :
    ∃ (D : Disk (Fin n)) (τ : Mask (Fin n) → Mask (Fin n)), Matched D m τ := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact ⟨_,_,Gap.matched_chain k⟩
  | succ n _ ih =>
    obtain ⟨D,τ,w⟩ := ih
    exact ⟨_,_,w.pad_more⟩

/-- The full existence and nonexistence classification for equal
counts of consecutive genera. -/
theorem classification (hn : 0 < n) (m : ℕ) :
    (∃ D : Disk (Fin n), Balanced D m) ↔ 0 < m ∧ 2*m+1 ≤ n := by
  have order : 0 < Fintype.card (Fin n) := by simpa using hn
  constructor
  · rintro ⟨W,hm,hg⟩
    have pos : 0 < m := by
      by_contra! h
      have e : m = 0 := by omega
      exact no_half W order (e ▸ hm)
    have cnt : 0 < frequency W (m+1) := hg.symm ▸ Nat.two_pow_pos _
    classical
    obtain ⟨s,hs⟩ := card_pos.mp cnt
    have g := (mem_filter.mp hs).2
    have b := boundaries_pos W s
    simp only [Gives,Fintype.card_fin] at g
    exact ⟨pos,by omega⟩
  · rintro ⟨a,b⟩
    obtain ⟨W,τ,h⟩ := all_sizes a b
    exact ⟨W,h.balanced order⟩

end MathResearch.Rigid
