import MathResearch.Chord.Prefix

/-!
# Boundary walks of a rigid four-regular graph

A word occupies distinct slots on an oriented circle. It has two
visits to every label. Empty slots subdivide an edge, allowing an
unfilled gap during the construction. Only the slot data of Chord.Disk
are reused. The turns here are those of Arredondo (2014), pp. 23–25,
with one sign per vertex and a transverse Euler circuit.

An arc just before a slot has two directions. The false bit denotes
the forward direction and the true bit the backward direction.
-/

namespace MathResearch.Rigid

open Chord Finset

abbrev Signal := Bit × Bit
abbrev Trace := ℕ → Signal
abbrev Arc := ℕ × Bool
abbrev Mask (ι : Type) := ι → Bool

variable {ι : Type} [Fintype ι] (D : Disk ι) (s : Mask ι)

def Free (k : ℕ) : Prop := ∀ i j, D.pos i j ≠ k

/-- Forward and backward colors at the four edges, in word order.
The two cyclic orders are (in1 in2 out1 out2) and its inverse. -/
def Turn (rev : Bool) (a b c d : Signal) : Prop :=
  if rev then a.1 = d.1 ∧ d.2 = b.1 ∧ b.2 = c.2 ∧ c.1 = a.2
  else a.1 = c.2 ∧ c.1 = b.1 ∧ b.2 = d.1 ∧ d.2 = a.2

def Visits (f : Trace) : Prop :=
  ∀ i, Turn (s i) (f (D.L i)) (f (D.L i + 1)) (f (D.R i)) (f (D.R i + 1))

structure Valid (f : Trace) : Prop where
  visits : Visits D s f
  straight : ∀ k, Free D k → f (k+1) = f k
  close : f D.slots = f 0

abbrev Colorings := {f : Trace // Valid D s f}

/-- The four oriented turns between the arcs before and after
the two visits at slots x and y. -/
def steps (x y : ℕ) (rev : Bool) : List (Arc × Arc) :=
  if rev then [((x,false),(y+1,false)), ((y+1,true),(x+1,false)),
               ((x+1,true),(y,true)), ((y,false),(x,true))]
  else [((x,false),(y,true)), ((y,false),(x+1,false)),
        ((x+1,true),(y+1,false)), ((y+1,true),(x,true))]

inductive Join : Arc → Arc → Prop
  | close (b : Bool) : Join (D.slots,b) (0,b)
  | straight (k : ℕ) (b : Bool) (h : Free D k) : Join (k+1,b) (k,b)
  | vertex (i : ι) {a b : Arc} (h : (a,b) ∈ steps (D.L i) (D.R i) (s i)) : Join a b

abbrev Components := Quot (Join D s)

noncomputable def boundaries : ℕ := Nat.card (Components D s)

instance finiteComponents : Finite (Components D s) := by
  let f : Fin (D.slots + 1) × Bool → Components D s :=
    fun p => Quot.mk _ (p.1.val,p.2)
  have rep (k : ℕ) (b : Bool) : ∃ i, f i = Quot.mk (Join D s) (k,b) := by
    induction k with
    | zero => exact ⟨(⟨0, by omega⟩,b),rfl⟩
    | succ k ih =>
      by_cases e : k + 1 < D.slots + 1
      · exact ⟨(⟨k+1,e⟩,b),rfl⟩
      · have free : Free D k := by
          intro i a
          have := D.bounds i a
          omega
        obtain ⟨i,hi⟩ := ih
        exact ⟨i,hi.trans (Quot.sound (.straight k b free)).symm⟩
  apply Finite.of_surjective f
  intro q
  exact Quot.inductionOn q fun p => rep p.1 p.2

theorem boundaries_pos : 0 < boundaries D s := by
  haveI : Nonempty (Components D s) := ⟨Quot.mk _ (0,false)⟩
  exact Nat.card_pos

def readArc (f : Trace) (a : Arc) : Bit := if a.2 then (f a.1).2 else (f a.1).1

theorem valid_iff (f : Trace) :
    Valid D s f ↔ ∀ a b, Join D s a b → readArc f a = readArc f b := by
  constructor
  · rintro h a b move
    cases move with
    | close j => simp [readArc, h.close]
    | straight k j free => simp [readArc, h.straight k free]
    | vertex i turn =>
      have t := h.visits i
      cases e : s i <;> simp [Turn, steps, e] at turn t <;>
        rcases turn with h | h | h | h <;>
        obtain ⟨rfl,rfl⟩ := h <;> simp [readArc,t.1,t.2.1,t.2.2.1,t.2.2.2]
  · intro h
    constructor
    · intro i
      have v : ∀ p ∈ steps (D.L i) (D.R i) (s i), readArc f p.1 = readArc f p.2 :=
        fun p m => h _ _ (.vertex i m)
      cases e : s i <;> simp [e,steps,Turn,readArc] at v ⊢ <;> exact v
    · intro k free
      exact Prod.ext (h _ _ (.straight k false free)) (h _ _ (.straight k true free))
    · exact Prod.ext (h _ _ (.close false)) (h _ _ (.close true))

def colorEquiv : (Components D s → Bit) ≃ Colorings D s where
  toFun g := ⟨fun k => (g (Quot.mk _ (k,false)), g (Quot.mk _ (k,true))), by
    refine (valid_iff D s _).mpr ?_
    rintro ⟨k,a⟩ ⟨l,b⟩ h
    cases a <;> cases b <;> exact congrArg g (Quot.sound h)⟩
  invFun f := Quot.lift (readArc f.val) ((valid_iff D s _).mp f.property)
  left_inv g := by
    funext q
    induction q using Quot.inductionOn with
    | _ p => rcases p with ⟨k,a⟩; cases a <;> rfl
  right_inv _ := rfl

theorem color_count : Nat.card (Colorings D s) = 2 ^ boundaries D s := by
  classical
  letI := Fintype.ofFinite (Components D s)
  rw [← Nat.card_congr (colorEquiv D s), boundaries]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Bit, ZMod.card]

instance finiteColors : Finite (Colorings D s) :=
  Finite.of_equiv _ (colorEquiv D s)

/-- Exact Euler relation for the genus of a mask. -/
def Gives (g : ℕ) : Prop := 2 * g + boundaries D s = Fintype.card ι + 2

noncomputable def frequency (g : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun s : Mask ι => Gives D s g)).card

def Balanced (m : ℕ) : Prop :=
  frequency D m = 2 ^ (Fintype.card ι - 1) ∧ frequency D (m+1) = 2 ^ (Fintype.card ι - 1)

end MathResearch.Rigid
