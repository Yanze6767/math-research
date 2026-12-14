import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range

/-!
# Two prescribed vacancies and one missing distance in one-based positions
-/

namespace MathResearch.Hooks

def points (n : ℕ) : List ℕ := ((List.range n).map Nat.succ).reverse
def ends (E : List (ℕ × ℕ)) := E.flatMap fun e => [e.2,e.2+e.1]

/-- Pairs are supplied in descending order of distance. The entries in E
are (distance, starting position). The only omitted positions are p and q. -/
def Realizable (n m p q : ℕ) : Prop :=
  ∃ E : List (ℕ × ℕ), E.map Prod.fst = (points n).erase m ∧
    (p :: q :: ends E).Perm (points (2*n))

def parity (n m p q : ℕ) : Prop := (m+p+q)%2 = n/2%2

theorem mem_points {k n : ℕ} : k ∈ points n ↔ 1 ≤ k ∧ k ≤ n := by
  simp only [points,List.mem_reverse,List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,h,e⟩ => by omega,fun h => ⟨k-1,by omega,by omega⟩⟩

theorem points_parity (n : ℕ) : (points n).sum%2 = (n+n/2)%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : points (n+1) = (n+1) :: points n := by
      simp only [points,List.range_succ,List.map_append,List.map_cons,List.map_nil,
        List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]
    rw [step,List.sum_cons]
    by_cases h : n%2 = 1 <;> omega

theorem ends_parity (E : List (ℕ × ℕ)) :
    (ends E).sum%2 = (E.map Prod.fst).sum%2 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [show ends (e::E) = e.2 :: (e.2+e.1) :: ends E by rfl]
    simp only [List.map_cons,List.sum_cons]
    omega

theorem necessary {n m p q : ℕ} (hm : 1 ≤ m) (mn : m ≤ n)
    (h : Realizable n m p q) : parity n m p q := by
  obtain ⟨E,hE,hp⟩ := h
  have board := points_parity (2*n)
  rw [← hp.sum_eq,List.sum_cons,List.sum_cons] at board
  have distances := points_parity n
  rw [(List.perm_cons_erase (mem_points.mpr ⟨hm,mn⟩)).sum_eq,← hE,List.sum_cons] at distances
  have h₁ := ends_parity E
  unfold parity
  omega

/-- Exhaustion, with no node budget. -/
def possible : List ℕ → List ℕ → Bool
  | [], S => S.isEmpty
  | d::D, S => S.any fun i =>
    let T := S.erase i
    (T.contains (i+d)) && possible D (T.erase (i+d))

private theorem possible_iff (D S : List ℕ) :
    possible D S = true ↔ ∃ E, E.map Prod.fst = D ∧ (ends E).Perm S := by
  induction D generalizing S with
  | nil =>
    constructor
    · intro e
      simp only [possible,List.isEmpty_iff] at e
      exact ⟨[],rfl,by rw [e];rfl⟩
    · rintro ⟨E,t,h⟩
      simp only [List.map_eq_nil_iff] at t
      subst E
      have e := List.Perm.nil_eq h
      subst S
      rfl
  | cons d D ih =>
    simp only [possible,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
    constructor
    · rintro ⟨i,a,b,t⟩
      obtain ⟨E,e,h⟩ := (ih _).mp t
      refine ⟨(d,i)::E,by simp [e],?_⟩
      exact ((h.cons (i+d)).cons i).trans
        (((List.perm_cons_erase b).cons i).symm.trans (List.perm_cons_erase a).symm)
    · rintro ⟨(_|⟨⟨k,i⟩,E⟩),e,h⟩
      · contradiction
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      change (i :: (i+k) :: ends E).Perm S at h
      have z := h.erase i
      rw [List.erase_cons_head] at z
      have t := z.erase (i+k)
      rw [List.erase_cons_head] at t
      exact ⟨i,h.mem_iff.mp List.mem_cons_self,z.mem_iff.mp List.mem_cons_self,(ih _).mpr ⟨E,e,t⟩⟩

def test (n m p q : ℕ) : Bool :=
  possible ((points n).erase m) (((points (2*n)).erase p).erase q)

theorem test_iff {n m p q : ℕ} (hp : 1 ≤ p) (pq : p < q) (hq : q ≤ 2*n) :
    test n m p q = true ↔ Realizable n m p q := by
  have a : p ∈ points (2*n) := mem_points.mpr (by omega)
  have b : q ∈ (points (2*n)).erase p :=
    (List.mem_erase_of_ne (by omega : q ≠ p)).mpr (mem_points.mpr (by omega))
  have t := (List.perm_cons_erase a).trans ((List.perm_cons_erase b).cons p)
  rw [test,possible_iff]
  constructor
  · rintro ⟨E,e,h⟩
    exact ⟨E,e,((h.cons q).cons p).trans t.symm⟩
  · rintro ⟨E,e,h⟩
    exact ⟨E,e,(h.trans t).cons_inv.cons_inv⟩

end MathResearch.Hooks
