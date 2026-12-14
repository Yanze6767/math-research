import MathResearch.Edge.Prefixes
import MathResearch.Edge.Lift

/-!
# The weighted dictionary gives exact multiplicities
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [DecidableEq V]
variable (p : ι → Bool → V)

/-- A prefix ignores the masks at all unprocessed vertices. Their common
    multiplicity cancels when the list contains the entire ground set. -/
theorem partial_score {l : List ι} (hl : l.Nodup) (f : Finset V → ℕ) :
    (build p l).score f * 2^(Fintype.card ι) =
      (∑ s : Mask ι, f (stage p l.toFinset s)) * 2^l.length := by
  induction l generalizing f with
  | nil =>
    simp [build,Weights.start_score,stage_zero,Mask,mul_comm]
  | cons i l ih =>
    have h := List.nodup_cons.mp hl
    have ne : i ∉ l.toFinset := by simpa using h.1
    rw [score_step,ih h.2,List.toFinset_cons,doubled_step p _ ne,List.length_cons,
      pow_succ]
    ac_rfl

noncomputable def table := build p (univ : Finset ι).toList

theorem exact_score (f : Finset V → ℕ) :
    (table p).score f = ∑ s : Mask ι, f (space (chooseRow p s)) := by
  have h := partial_score p (nodup_toList (univ : Finset ι)) f
  rw [length_toList,card_univ,toList_toFinset] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) h

variable {D : Disk ι}

namespace Model

variable (B : Model D V) (k g : ℕ)

/-- Both coordinates are ordinary natural numbers. The first is genus,
    the second is the half-rank after cutting the edge. -/
def grade (U : Finset V) := (height B.form (plus U B.t), height B.form U)

noncomputable def tally (d : ℕ) :=
  (table (B.pair k)).score fun U => if B.grade U = (g,d) then 1 else 0

theorem tally_eq (d : ℕ) :
    B.tally k g d =
    (univ.filter (fun s : Mask ι => (handles (Form.matrix D s),handles (cut D s k)) = (g,d))).card := by
  rw [tally,exact_score,card_filter]
  refine sum_congr rfl fun s _ => ?_
  change (if B.grade (B.state s k) = (g,d) then 1 else 0) = _
  rw [grade,extended_height,state_height]

end Model

end MathResearch.Rigid.Edge
