import MathResearch.Skolem.Expansion

/-!
# Selecting the two even coordinates
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

def evenSlots (d : Index n) := univ.filter (fun i => d i % 2 = 0)

@[simp] theorem mem_evenSlots (d : Index n) (i : Fin n) :
    i ∈ evenSlots d ↔ d i % 2 = 0 := by simp [evenSlots]

theorem even_iff (d : Index n) : hasEven d ↔ (evenSlots d).Nonempty := by
  simp [hasEven,Finset.Nonempty]

private theorem shifts {p : L n} (h : ∀ d, hasEven d → p d = 0)
    (i : Fin n) {d : Index n} (hd : hasEven d) : (V i * p) d = 0 := by
  obtain ⟨k,hk⟩ := hd
  rw [V,cf_symm,h _ ⟨k,?_⟩,h _ ⟨k,?_⟩,add_zero] <;>
    simp only [Pi.sub_apply,Pi.add_apply,axis] <;> split <;> omega

theorem cf_base (s : Finset (Pair n)) (d : Index n) (h : hasEven d) : base s d = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    obtain ⟨k,hk⟩ := h
    rw [base,prod_empty,mul_one,outside]
    have e := diff_prod (fun _ : Fin n => 1) d
    rw [e]
    apply prod_eq_zero (mem_univ k)
    simp [difference,show d k ≠ 1 by omega,show d k ≠ -1 by omega]
  | @insert e s he ih =>
    rw [base_insert he,B,sub_mul,cf_sub,shifts ih _ h,shifts ih _ h,sub_zero]

theorem cf_C (e : Pair n) {d : Index n} (h : hasEven d) :
    (C e * deleted e) d = -Q e d := by
  rw [C,sub_mul,add_mul,cf_sub,cf_add,deleted,shifts (cf_base _) _ h,cf_two,
    cf_base _ _ h,Q,deleted]
  simp

/-- Shifting each of two different coordinates by a unit flips precisely their parities. -/
private theorem shifts_two {r s : Fin n} (hrs : r ≠ s) {u v : ℤ}
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    {d : Index n} (hne : evenSlots d ≠ {r,s}) :
    hasEven (d - axis r u - axis s v) := by
  by_contra h
  apply hne
  ext i
  simp only [mem_evenSlots,mem_insert,mem_singleton]
  have a : (d - axis r u - axis s v) i % 2 ≠ 0 := fun e => h ⟨i,e⟩
  simp only [Pi.sub_apply,axis] at a
  by_cases hi : i = r
  · simp only [hi,if_true,if_neg hrs] at a
    simp only [hi,true_or,iff_true]
    omega
  · by_cases hj : i = s
    · simp only [hj,if_neg hrs.symm,if_true] at a
      simp only [hj,or_true,iff_true]
      omega
    · simp [hi,hj] at a
      simp [hi,hj,a]

theorem cf_Q_zero {e : Pair n} (he : e ∈ pairs n) {d : Index n}
    (hne : evenSlots d ≠ {e.1,e.2}) : Q e d = 0 := by
  obtain ⟨r,s⟩ := e
  have ne : r ≠ s := ((mem_pairs r s).mp he).ne
  have z (u v : ℤ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
      deleted (r,s) (d - axis r u - axis s v) = 0 :=
    cf_base _ _ (shifts_two ne hu hv hne)
  rw [Q,mul_assoc]
  simp only [U,cf_symm]
  have e1 (i : Fin n) (x : Index n) : x + axis i 1 = x - axis i (-1) := by simp
  rw [e1,e1,e1,z _ _ (by simp) (by simp),z _ _ (by simp) (by simp),
    z _ _ (by simp) (by simp),z _ _ (by simp) (by simp)]
  simp

theorem correction {d : Index n} (h : hasEven d) :
    ((arrangements d).card : ZMod 4) = -2 * (((∑ e ∈ pairs n, Q e d) : ℤ) : ZMod 4) := by
  obtain ⟨z,hz⟩ := expand_P n
  rw [count_mod h,hz,cf_add,cf_add,cf_two,cf_four,full,cf_base _ _ h,cf_sum]
  simp only [cf_C _ h,sum_neg_distrib]
  push_cast
  have zero : (4 : ZMod 4) = 0 := by decide +kernel
  rw [zero]
  ring

theorem not_two {d : Index n} (h : hasEven d) (hne : (evenSlots d).card ≠ 2) :
    ((arrangements d).card : ZMod 4) = 0 := by
  rw [correction h,sum_eq_zero,Int.cast_zero,mul_zero]
  rintro ⟨r,s⟩ he
  refine cf_Q_zero he ?_
  intro eq
  have ne := ((mem_pairs _ _).mp he).ne
  exact hne (by simp [eq,ne])

theorem two {d : Index n} {r s : Fin n} (hrs : r < s) (hd : evenSlots d = {r,s}) :
    ((arrangements d).card : ZMod 4) = -2 * ((Q (r,s) d : ℤ) : ZMod 4) := by
  have h : hasEven d := (even_iff _).mpr ⟨r,by simp [hd]⟩
  rw [correction h,sum_eq_single_of_mem (r,s) ((mem_pairs r s).mpr hrs)]
  rintro ⟨u,v⟩ huv ne
  refine cf_Q_zero huv ?_
  rw [hd]
  intro eq
  have e : r ∈ ({u,v} : Finset (Fin n)) := by rw [← eq];simp
  have f : s ∈ ({u,v} : Finset (Fin n)) := by rw [← eq];simp
  have lt := (mem_pairs _ _).mp huv
  simp only [mem_insert,mem_singleton] at e f
  apply ne
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end
end MathResearch.Skolem
