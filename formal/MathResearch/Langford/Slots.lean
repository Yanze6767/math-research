import MathResearch.Langford.Linear

/-!
# Disjoint intervals and a checked removal operation
-/

namespace MathResearch.Langford

open Near

structure Slot where
  start : Lin
  width : Lin
  deriving Repr

/-- Lay the given widths side by side, including possible empty pieces. -/
def layout (x : Lin) : List Lin → List Slot
  | [] => []
  | w :: ws => ⟨x,w⟩ :: layout (x.add w) ws

def finish (x : Lin) : List Lin → Lin
  | [] => x
  | w :: ws => finish (x.add w) ws

def pop : ℕ → List Slot → Option (Slot × List Slot)
  | _, [] => none
  | 0, s :: ss => some (s,ss)
  | i+1, s :: ss =>
    match pop i ss with
    | none => none
    | some (a,rs) => some (a,s :: rs)

variable (i j k : ℕ)

def region (s : Slot) : Set ℤ :=
  within (s.start.atN i j k) (s.start.atN i j k + s.width.atN i j k - 1)

/-- These intervals can be reserved for future use, in any order. -/
def Free : Set ℤ → List Slot → Prop
  | _, [] => True
  | P, s :: ss => region i j k s ⊆ P ∧ Free (P \ region i j k s) ss

variable {i j k} {P Q : Set ℤ} {s : Slot} {ss rs : List Slot}

theorem Free.enlarge (h : Free i j k P ss) (sub : P ⊆ Q) : Free i j k Q ss := by
  induction ss generalizing P Q with
  | nil => trivial
  | cons a ss ih =>
    rw [Free] at h ⊢
    exact ⟨h.1.trans sub,ih h.2 (fun _ hz => ⟨sub hz.1,hz.2⟩)⟩

theorem extract {m : ℕ} (he : pop m ss = some (s,rs)) (h : Free i j k P ss) :
    region i j k s ⊆ P ∧ Free i j k (P \ region i j k s) rs := by
  induction ss generalizing P rs m with
  | nil => simp [pop] at he
  | cons a ss ih =>
    rw [Free] at h
    cases m with
    | zero =>
      simp only [pop,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact h
    | succ m =>
      cases hh : pop m ss with
      | none => simp [pop,hh] at he
      | some pair =>
        obtain ⟨b,bs⟩ := pair
        simp only [pop,hh,Option.some.injEq,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        obtain ⟨sub,rest⟩ := ih hh h.2
        refine ⟨fun _ z => (sub z).1,?_⟩
        rw [Free]
        exact ⟨fun _ z => ⟨h.1 z,fun t => (sub t).2 z⟩,
          rest.enlarge (fun _ z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩)⟩

theorem layout_ok (i j k : ℕ) (x : Lin) (ws : List Lin) :
    x.atN i j k ≤ (finish x ws).atN i j k ∧
    Free i j k (within (x.atN i j k) ((finish x ws).atN i j k - 1)) (layout x ws) := by
  induction ws generalizing x with
  | nil => exact ⟨le_rfl,trivial⟩
  | cons w ws ih =>
    obtain ⟨le,ok⟩ := ih (x.add w)
    rw [Lin.at_add] at le ok
    have hw := Lin.nonneg i j k w
    rw [finish,layout,Free]
    refine ⟨by omega,?_,ok.enlarge ?_⟩
    · intro u hu
      simp only [region,mem_within] at hu ⊢
      omega
    · intro u hu
      simp only [Set.mem_diff,region,mem_within] at hu ⊢
      omega

end MathResearch.Langford
