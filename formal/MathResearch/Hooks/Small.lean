import MathResearch.Hooks.Pairs

/-!
# The complete exception list in orders one through six
-/

namespace MathResearch.Hooks

/-- One representative up to reversal. Positions are one-based. -/
def failures : ℕ → List (ℕ × ℕ × ℕ)
  | 2 => [(2,2,3)]
  | 3 => [(2,1,4),(1,2,4),(2,2,5),(2,3,4)]
  | 4 => [(2,1,5),(2,2,6),(1,2,7),(1,3,4),(3,3,4),(1,3,6),(1,4,5)]
  | 5 => [(1,4,5),(1,4,7),(1,5,6),(5,5,6)]
  | 6 => [(1,5,7),(2,6,7),(4,6,7)]
  | _ => []

def excepted (n m p q : ℕ) : Bool :=
  (failures n).contains (m,p,q) ||
  (failures n).contains (m,2*n+1-q,2*n+1-p)

private def check (n m : ℕ) : Bool :=
  (points (2*n)).all fun p => (points (2*n)).all fun q =>
    if p < q ∧ (m+p+q)%2 = n/2%2 then test n m p q == !excepted n m p q else true

set_option maxHeartbeats 4000000 in
private theorem verified : (points 6).all (fun n => (points n).all (check n)) = true := by
  decide +kernel

theorem small {n m p q : ℕ} (hn : n ≤ 6) (hm : 1 ≤ m) (mn : m ≤ n)
    (hp : 1 ≤ p) (pq : p < q) (hq : q ≤ 2*n) :
    Realizable n m p q ↔ parity n m p q ∧ excepted n m p q = false := by
  have t : 1 ≤ n := by omega
  have a := List.all_eq_true.mp verified n (mem_points.mpr ⟨t,hn⟩)
  have b := List.all_eq_true.mp a m (mem_points.mpr ⟨hm,mn⟩)
  unfold check at b
  have c := List.all_eq_true.mp b p (mem_points.mpr ⟨hp,by omega⟩)
  have d := List.all_eq_true.mp c q (mem_points.mpr ⟨by omega,hq⟩)
  by_cases e : parity n m p q
  · rw [if_pos ⟨pq,e⟩,beq_iff_eq] at d
    rw [← test_iff hp pq hq,d,eq_true e,true_and]
    cases excepted n m p q <;> decide
  · exact ⟨fun h => (e (necessary hm mn h)).elim,fun h => (e h.1).elim⟩

theorem obstruction {n m p q : ℕ} (hm : 1 ≤ m) (mn : m ≤ n)
    (hp : 1 ≤ p) (pq : p < q) (hq : q ≤ 2*n) (h : Realizable n m p q) :
    parity n m p q ∧ excepted n m p q = false := by
  rcases le_or_gt n 6 with u|u
  · exact (small u hm mn hp pq hq).mp h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' u
    exact ⟨necessary hm mn h,rfl⟩

/-- A known exception in the extended Rosa case m=n. -/
theorem refutation : parity 2 2 2 3 ∧ ¬Realizable 2 2 2 3 := by
  exact ⟨rfl,fun h => Bool.noConfusion (obstruction (by decide) (by decide)
    (by decide) (by decide) (by decide) h).2⟩
end MathResearch.Hooks
