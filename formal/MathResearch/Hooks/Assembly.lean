import MathResearch.Hooks.Placement
import MathResearch.Hooks.Pairs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-!
# Turning disjoint local packings into the prescribed global word
-/

namespace MathResearch.Hooks

open Near

private theorem collect {D : List ℕ} (nd : D.Nodup) (w : ℕ → ℕ) (P : ℕ → Prop)
    (read : ∀ d ∈ D, ∃ i, 1 ≤ d ∧ P i ∧ P (i+d) ∧ w i = d ∧ w (i+d) = d) :
    ∃ E, E.map Prod.fst = D ∧ (ends E).Nodup ∧
      ∀ i ∈ ends E, P i ∧ w i ∈ D := by
  induction D with
  | nil => exact ⟨[],rfl,by simp [ends]⟩
  | cons d D ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨i,hp,a,b,c,e⟩ := read d List.mem_cons_self
    obtain ⟨E,eq,t,s⟩ := ih nd (fun x hx => read x (List.mem_cons_of_mem _ hx))
    refine ⟨(d,i)::E,by simp [eq],?_⟩
    rw [show ends ((d,i)::E) = i :: (i+d) :: ends E by rfl]
    constructor
    · rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      exact ⟨fun h => h.elim (by omega) (fun h' => out (c ▸ (s i h').2)),
        fun h => out (e ▸ (s _ h).2),t⟩
    · intro j hj
      simp only [List.mem_cons] at hj ⊢
      rcases hj with rfl|rfl|h
      · exact ⟨a,Or.inl c⟩
      · exact ⟨b,Or.inl e⟩
      · exact ⟨(s j h).1,Or.inr (s j h).2⟩

private theorem ends_length (E : List (ℕ × ℕ)) : (ends E).length = 2*E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [show ends (e::E) = e.2 :: (e.2+e.1) :: ends E by rfl]
    simp only [List.length_cons]
    omega

/-- The packing language uses integers for offsets. Here the positions
have already been shifted from the zero-based coordinates of the checker. -/
theorem from_pack {n m p q : ℕ} (hm : 1 ≤ m) (mn : m ≤ n)
    (hp : 1 ≤ p) (pq : p < q) (hq : q ≤ 2*n)
    (pack : Pack {x | 1 ≤ x ∧ x ≤ 2*(n:ℤ) ∧ x ≠ p ∧ x ≠ q}
                 {d | 1 ≤ d ∧ d ≤ (n:ℤ) ∧ d ≠ m}) :
    Realizable n m p q := by
  obtain ⟨w,hw⟩ := pack
  let P := fun i : ℕ => 1 ≤ i ∧ i ≤ 2*n ∧ i ≠ p ∧ i ≠ q
  let W := fun i : ℕ => (w i).toNat
  have nd : (points n).Nodup :=
    List.nodup_reverse.mpr (List.nodup_range.map Nat.succ_injective)
  have read (d : ℕ) (hd : d ∈ (points n).erase m) :
      ∃ i, 1 ≤ d ∧ P i ∧ P (i+d) ∧ W i = d ∧ W (i+d) = d := by
    rw [nd.mem_erase_iff,mem_points] at hd
    obtain ⟨i,j,a,b,c,e,f⟩ := hw d (by simp only [Set.mem_setOf_eq];omega)
    simp only [Set.mem_setOf_eq] at a b
    refine ⟨i.toNat,hd.2.1,?_,?_,?_,?_⟩
    · dsimp only [P]; omega
    · dsimp only [P]; omega
    · dsimp only [W]
      rw [show (i.toNat:ℤ) = i by omega,e,Int.toNat_natCast]
    · dsimp only [W]
      rw [show ((i.toNat+d:ℕ):ℤ) = j by omega,f,Int.toNat_natCast]
  obtain ⟨E,eq,t,s⟩ := collect (nd.erase m) W P read
  refine ⟨E,eq,?_⟩
  have z : (p :: q :: ends E).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun h => h.elim (by omega) (fun h' => (s _ h').1.2.2.1 rfl),
      fun h => (s _ h).1.2.2.2 rfl,t⟩
  have sub : (p :: q :: ends E) ⊆ points (2*n) := by
    intro i hi
    rw [mem_points]
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|h
    · omega
    · omega
    · exact ⟨(s i h).1.1,(s i h).1.2.1⟩
  apply (z.subperm sub).perm_of_length_le
  have len (k : ℕ) : (points k).length = k := by simp [points]
  have x := congrArg List.length eq
  rw [List.length_map,List.length_erase_of_mem (mem_points.mpr ⟨hm,mn⟩),len] at x
  rw [len,List.length_cons,List.length_cons,ends_length]
  omega

end MathResearch.Hooks
