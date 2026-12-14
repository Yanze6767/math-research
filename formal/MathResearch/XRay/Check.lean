import MathResearch.XRay.Search
import Mathlib.Data.List.Sort

/-!
# Exhaustive search restricted to involutions
-/

namespace MathResearch.XRay.Small

open Finset

variable {n : ℕ}

theorem transpose (p : Perm n) : xray p.symm = xray p := by
  funext s
  symm
  apply card_bij (fun i _ => p i)
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [Equiv.symm_apply_apply,add_comm];exact h⟩
  · exact fun _ _ _ _ h => p.injective h
  · intro j hj
    refine ⟨p.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,p.apply_symm_apply _⟩
    rw [Equiv.apply_symm_apply,add_comm]
    exact (mem_filter.mp hj).2

theorem self_inverse {p : Perm n} (one : degeneracy p = 1) :
    ∀ i, p (p i) = i := by
  have h := (deg_one_iff p).mp one _ (transpose p)
  intro i
  exact (congrArg (fun q : Perm n => q (p i)) h.symm).trans (p.symm_apply_apply _)

def mask : List ℕ → ℕ
  | [] => 0
  | s::t => 2^s ||| mask t

theorem present {d : List ℕ} {s : ℕ} (hs : s ∈ d) : (mask d).testBit s = true := by
  induction d with
  | nil => simp at hs
  | cons t d ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    exact (List.mem_cons.mp hs).imp Eq.symm ih

def triple (d : List ℕ) : Bool :=
  let b := mask d
  (b &&& (b >>> 1) &&& (b >>> 2)) != 0

theorem triple_of_mem {s : ℕ} {d : List ℕ} (u : s ∈ d) (v : s+1 ∈ d) (w : s+2 ∈ d) :
    triple d = true := by
  have bit : (mask d &&& (mask d >>> 1) &&& (mask d >>> 2)).testBit s = true := by
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,add_comm 1 s,add_comm 2 s,
      present u,present v,present w]
    decide
  unfold triple
  simp only [bne_iff_ne]
  intro eq
  simp [eq] at bit

abbrev earlier (a b : Entry n) := a.1.val ≤ b.1.val

def test (allowed : List (Entry n) → Bool) (L : List (Entry n)) : Bool :=
  let d := L.map diag
  !triple d || allowed L ||
    alternative (L.insertionSort earlier) (List.finRange n) ((L.insertionSort earlier).map diag) false

theorem test_correct {p : Perm n} {s : ℕ} (one : degeneracy p = 1) (has : run p s 3)
    {allowed : List (Entry n) → Bool} {L : List (Entry n)}
    (rows : (L.map Prod.fst).Perm (List.finRange n))
    (agree : ∀ z ∈ L, p z.1 = z.2)
    (ok : test allowed L = true) : allowed L = true := by
  have mem (t : ℕ) (lt : t < 3) : s+t ∈ L.map diag := by
    obtain ⟨i,h⟩ := (xray_pos p _).mp (has t lt)
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (rows.mem_iff.mpr (List.mem_finRange i))
    exact List.mem_map.mpr ⟨z,hz,by rw [diag,← agree z hz,e,h]⟩
  have tr : triple (L.map diag) = true :=
    triple_of_mem (s := s) (mem 0 (by decide)) (mem 1 (by decide)) (mem 2 (by decide))
  simp only [test,tr,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  have perm := List.perm_insertionSort earlier L
  exact ok.resolve_right (fun h => second ((perm.map _).trans rows)
    (fun z hz => agree z (perm.mem_iff.mp hz)) h one)

def branch (allowed : List (Entry n) → Bool) :
    ℕ → List (Fin n) → List (Entry n) → Bool
  | _, [], L => test allowed L
  | 0, _::_, _ => false
  | fuel+1, a::t, L =>
    (a::t).all fun b =>
      if b == a then branch allowed fuel t ((a,a)::L)
      else branch allowed fuel (t.erase b) ((a,b)::(b,a)::L)

theorem branch_correct {p : Perm n} {s : ℕ} (one : degeneracy p = 1) (has : run p s 3)
    {allowed : List (Entry n) → Bool} {fuel : ℕ} {free : List (Fin n)} {L : List (Entry n)}
    (cover : (free ++ L.map Prod.fst).Perm (List.finRange n))
    (closed : ∀ i ∈ free, p i ∈ free)
    (agree : ∀ z ∈ L, p z.1 = z.2)
    (ok : branch allowed fuel free L = true) :
    ∃ R : List (Entry n), (R.map Prod.fst).Perm (List.finRange n) ∧
      (∀ z ∈ R, p z.1 = z.2) ∧ allowed R = true := by
  have inv := self_inverse one
  induction fuel generalizing free L with
  | zero =>
    cases free with
    | nil => exact ⟨L,cover,agree,test_correct one has cover agree ok⟩
    | cons a t => simp [branch] at ok
  | succ fuel ih =>
    cases free with
    | nil => exact ⟨L,cover,agree,test_correct one has cover agree ok⟩
    | cons a t =>
      rw [branch,List.all_eq_true] at ok
      have ha := closed a List.mem_cons_self
      specialize ok (p a) ha
      have nd := (cover.symm.nodup (List.nodup_finRange n)).of_append_left
      obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
      by_cases e : p a = a
      · simp only [e,beq_self_eq_true,if_true] at ok
        refine ih (List.perm_middle.trans cover) ?_ ?_ ok
        · intro i hi
          refine (List.mem_cons.mp (closed i (List.mem_cons_of_mem _ hi))).resolve_left ?_
          intro g
          exact na ((p.injective (g.trans e.symm)) ▸ hi)
        · simpa [e] using agree
      · simp only [beq_iff_eq,e,if_false] at ok
        have ht := (List.mem_cons.mp ha).resolve_left e
        have u := List.perm_cons_erase ht
        have nb := (List.nodup_cons.mp (u.nodup nt)).1
        refine ih ?_ ?_ ?_ ok
        · apply List.perm_middle.trans
          refine List.Perm.trans (List.Perm.cons a ?_) cover
          exact List.perm_middle.trans (u.symm.append_right _)
        · intro i hi
          have it := List.mem_of_mem_erase hi
          have ne : p i ≠ p a := fun g => na ((p.injective g) ▸ it)
          rw [List.mem_erase_of_ne ne]
          refine (List.mem_cons.mp (closed i (List.mem_cons_of_mem _ it))).resolve_left ?_
          intro g
          exact nb ((p.injective (g.trans (inv a).symm)) ▸ hi)
        · simpa [inv] using agree

theorem checked {p : Perm n} {s : ℕ} (one : degeneracy p = 1) (has : run p s 3)
    {allowed : List (Entry n) → Bool}
    (ok : branch allowed n (List.finRange n) [] = true) :
    ∃ R : List (Entry n), (R.map Prod.fst).Perm (List.finRange n) ∧
      (∀ z ∈ R, p z.1 = z.2) ∧ allowed R = true :=
  branch_correct one has (by simp) (fun _ _ => List.mem_finRange _) (by simp) ok

end MathResearch.XRay.Small
