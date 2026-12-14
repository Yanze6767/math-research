import MathResearch.XRay.Check
import MathResearch.XRay.Turn

/-!
# The complete list at order nine
-/

namespace MathResearch.XRay.Small

open Finset

def matchesAll (p : Perm 9) (L : List (Entry 9)) : Bool :=
  L.all fun z => p z.1 == z.2

def listed (L : List (Entry 9)) : Bool :=
  matchesAll (perm 2) L || matchesAll (turn (perm 2)) L

set_option maxHeartbeats 30000000 in
theorem nine : branch listed 9 (List.finRange 9) [] = true := by decide +kernel

end MathResearch.XRay.Small
