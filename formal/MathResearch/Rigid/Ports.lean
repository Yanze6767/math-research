import MathResearch.Rigid.Boundary

/-!
# A rigid word with one open gap

Expose the four ports A, B, C, D at the beginning, before and
after the gap, and at the end. Signals at A and C have incoming
color first. At B and D it is the second coordinate. A four-cycle
states which outgoing color equals each incoming color.
-/

namespace MathResearch.Rigid

open Chord Finset

inductive Cycle
  | abcd | abdc | acbd | acdb | adbc | adcb
  deriving DecidableEq

namespace Cycle

def state (q : Cycle) (a b c d : Signal) : Prop :=
  match q with
  | abcd => a.1 = b.1 ∧ b.2 = c.2 ∧ c.1 = d.1 ∧ d.2 = a.2
  | abdc => a.1 = b.1 ∧ b.2 = d.1 ∧ d.2 = c.2 ∧ c.1 = a.2
  | acbd => a.1 = c.2 ∧ c.1 = b.1 ∧ b.2 = d.1 ∧ d.2 = a.2
  | acdb => a.1 = c.2 ∧ c.1 = d.1 ∧ d.2 = b.1 ∧ b.2 = a.2
  | adbc => a.1 = d.1 ∧ d.2 = b.1 ∧ b.2 = c.2 ∧ c.1 = a.2
  | adcb => a.1 = d.1 ∧ d.2 = c.2 ∧ c.1 = b.1 ∧ b.2 = a.2

instance (q : Cycle) (a b c d : Signal) : Decidable (q.state a b c d) := by
  unfold state
  cases q <;> infer_instance

def start (s : Bool) : Cycle := if s then adbc else acbd

theorem initial (s : Bool) (a b c d : Signal) :
    (start s).state a b c d ↔ Turn s a b c d := by
  cases s <;> rfl

/-- New port order A,D,E,F renamed A,B,C,D after each layer. -/
def advance (q : Cycle) (s t : Bool) : Cycle :=
  match q with
  | abcd | acbd => if t then acdb else adcb
  | adbc | adcb => if t then abcd else abdc
  | abdc => if s then (if t then acdb else abdc) else (if t then abcd else adcb)
  | acdb => if s then (if t then abcd else adcb) else (if t then acdb else abdc)

/-- Arrival and departure at the surviving port of the old word. -/
def through (t : Bool) (e f : Signal) : Signal :=
  if t then (f.2,e.2) else (e.1,f.1)

def beforeB (q : Cycle) (a d x : Bit) : Bit :=
  match q with
  | abcd | abdc => a
  | acbd | adcb => x
  | acdb | adbc => d

def beforeC (q : Cycle) (a d x : Bit) : Bit :=
  match q with
  | acbd | acdb => a
  | abcd | adbc => x
  | abdc | adcb => d

def oldB (q : Cycle) (s t : Bool) (a d e f : Signal) : Signal :=
  let x := through t e f
  let y := q.beforeB a.1 d.2 x.1
  if s = t then (x.2,x.1) else (y,y)

def oldC (q : Cycle) (s t : Bool) (a d e f : Signal) : Signal :=
  let x := through t e f
  let y := q.beforeC a.1 d.2 x.1
  if s = t then (y,y) else x

def innerG (s : Bool) (b c : Signal) : Signal :=
  if s then (b.2,c.2) else (c.1,b.1)

def innerH (s : Bool) (b c : Signal) : Signal :=
  if s then (b.1,c.1) else (c.2,b.2)

set_option maxHeartbeats 1600000 in
/-- Exact elimination of the two old ports and the two internal
signals. In particular no unobserved internal color is free. -/
theorem transfer (q : Cycle) (s t : Bool) (a b c d e f g h : Signal) :
    (q.state a b c d ∧ Turn s b c g h ∧ Turn t e g h f) ↔
      (q.advance s t).state a d e f ∧ b = q.oldB s t a d e f ∧ c = q.oldC s t a d e f ∧
        g = innerG s b c ∧ h = innerH s b c := by
  cases q <;> cases s <;> cases t <;>
    simp [state,Turn,advance,oldB,oldC,through,beforeB,beforeC,innerG,innerH,Prod.ext_iff] <;>
    grind only

/-- Close A to D and B to C, with the names after relabeling. -/
def count : Cycle → ℕ
  | abdc | acdb => 1
  | _ => 3

def Closed (q : Cycle) := {p : Signal × Signal // q.state p.1 p.2 p.2 p.1}

theorem count_eq (q : Cycle) : Nat.card q.Closed = 2 ^ q.count := by
  unfold Closed
  rw [Nat.card_eq_fintype_card]
  cases q <;> decide +kernel

theorem pair (q : Cycle) (s t : Bool) :
    ((q.advance s t).count = 1 ∧ (q.advance (!s) (!t)).count = 3) ∨
    ((q.advance s t).count = 3 ∧ (q.advance (!s) (!t)).count = 1) := by
  cases q <;> cases s <;> cases t <;> decide +kernel

end Cycle

end MathResearch.Rigid
