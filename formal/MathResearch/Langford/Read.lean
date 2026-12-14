import MathResearch.Langford.Roots
import Lean

/-!
# Reading the block layouts as Lean expressions
-/

namespace MathResearch.Langford

/- This reader only constructs candidate terms of type Tree. Every accepted
term still has to satisfy Tree.check by kernel reduction. -/

open Lean

deriving instance ToExpr for Lin
deriving instance ToExpr for Plan
deriving instance ToExpr for Tree

namespace Reader

private def nat (s : String) : Except String ℕ :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"expected a natural number, found {s}"

private def width (s : String) : Except String Lin := do
  let [c,u,v,w] ← (s.splitOn ",").mapM nat | throw "expected four coefficients"
  return ⟨c,u,v,w⟩

private def plan (line : List String) : Except String Plan := do
  let p :: h :: w :: ws := line | throw "missing strip data"
  let p ← nat p
  let h ← nat h
  let ws ← ws.mapM width
  let m := ws.length
  if h > p || p > m then throw "invalid track cuts"
  let word := w.toList.map fun c => c.toNat - 'A'.toNat
  let mut slots := word
  let mut steps := #[]
  for k in [:m] do
    let l := slots.idxOf k
    if l ≥ slots.length then throw "missing first block"
    slots := slots.erase k
    let r := slots.idxOf k
    if r ≥ slots.length then throw "missing second block"
    slots := slots.erase k
    steps := steps.push (l,r)
  if !slots.isEmpty then throw "extra blocks"
  let widths := word.map fun k => ws[k]?.getD (Lin.num 0)
  return ⟨widths,steps.toList.take h,(steps.toList.drop h).take (p-h),steps.toList.drop p⟩

private partial def read : List String → Except String (Tree × List String)
  | [] => throw "incomplete tree"
  | line :: tail => do
    match line.splitOn " " with
    | [q] =>
      let q ← nat q
      if q ≥ 12 then throw "unknown branch"
      let (l,rs) ← read tail
      let (r,rs) ← read rs
      return (.branch q l r,rs)
    | fields => return (.leaf (← plan fields),tail)

def tree (s : String) : Except String Tree := do
  let lines := ((s.splitOn "\n").map String.trim).filter (!·.isEmpty)
  let (t,[]) ← read lines | throw "unused lines"
  return t

end Reader

elab "strips% " s:str : term => do
  match Reader.tree s.getString with
  | .error msg => throwError "{msg}"
  | .ok t => return toExpr t

end MathResearch.Langford
