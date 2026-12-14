import MathResearch.Rigid.Euler

/-!
# Removing the first row and column of a binary alternating matrix
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

/- Compare Wang, v2.0 (2026), Lemma 5.6. Here the criterion uses the
   first coordinate on the kernel and is derived by counting images. -/
open Form

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Mat (Option ι))

def inside (i j : ι) := M (some i) (some j)

def confined := ∀ z : Vector ι, eval M z = 0 → z none = 0

def put (a : Bit) (x : ι → Bit) : Vector ι
  | none => a
  | some i => x i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem tail_put (a : Bit) (x : ι → Bit) : tailBits (put a x) = x := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem put_tail (z : Vector ι) : put (z none) (tailBits z) = z := by
  funext i
  cases i <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vec_ext {x y : Vector ι} (a : x none = y none) (h : tailBits x = tailBits y) :
    x = y := by rw [← put_tail x,← put_tail y,a,h]

omit [DecidableEq ι] in
theorem tail_eval (x : ι → Bit) : tailBits (eval M (put 0 x)) = eval (inside M) x := by
  funext i
  simp [tailBits,eval,Fintype.sum_option,inside,put]

omit [DecidableEq ι] in
theorem tail_zero {x : Vector ι} (h : x none = 0) :
    tailBits (eval M x) = eval (inside M) (tailBits x) := by
  rw [← tail_eval,← h,put_tail]

def halfImage : Finset (Vector ι) := univ.image fun x => eval M (put 0 x)

theorem half_le : (halfImage M).card ≤ (outputs (inside M)).card * 2 := by
  have a : (halfImage M).card ≤ ((outputs (inside M)) ×ˢ (univ : Finset Bit)).card := by
    apply card_le_card_of_injOn (fun z : Vector ι => (tailBits z,z none))
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_outputs.mpr ⟨x,(tail_eval M x).symm⟩,mem_univ _⟩
    · intro x _ y _ e
      exact vec_ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  simpa [Bit] using a

theorem rank_inside_le : rank (inside M) ≤ rank M := by
  apply Nat.log_mono_right
  have h : outputs (inside M) ⊆ (outputs M).image tailBits := by
    intro y hy
    obtain ⟨x,rfl⟩ := mem_outputs.mp hy
    exact mem_image.mpr ⟨_,eval_mem M (put 0 x),tail_eval M x⟩
  exact (card_le_card h).trans card_image_le

theorem rank_le_two : rank M ≤ rank (inside M) + 2 := by
  let f := fun z => z + eval M (point none 1)
  have h : outputs M ⊆ halfImage M ∪ (halfImage M).image f := by
    intro y hy
    obtain ⟨x,rfl⟩ := mem_outputs.mp hy
    by_cases hx : x none = 0
    · exact mem_union_left _ (mem_image.mpr ⟨tailBits x,mem_univ _,by rw [← hx,put_tail]⟩)
    · have e : put 0 (tailBits x) + point none 1 = x := by
        have one : x none = 1 := by
          have : ∀ b : Bit, b ≠ 0 → b = 1 := by decide +kernel
          exact this _ hx
        funext i
        cases i <;> simp [put,point,tailBits,one]
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr
        ⟨tailBits x,mem_univ _,rfl⟩,by simp only [f,← eval_add,e]⟩)
  have a := (card_le_card h).trans (card_union_le _ _)
  have b := card_image_le (s := halfImage M) (f := f)
  have d := half_le M
  have e : (outputs M).card ≤ (outputs (inside M)).card * 4 := by omega
  rw [outputs_power,outputs_power,show 4 = 2^2 from rfl,← pow_add] at e
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) e

theorem rank_le_one (h : ¬confined M) : rank M ≤ rank (inside M) + 1 := by
  unfold confined at h
  push_neg at h
  obtain ⟨z,hz,ne⟩ := h
  have a : outputs M ⊆ halfImage M := by
    intro y hy
    obtain ⟨x,rfl⟩ := mem_outputs.mp hy
    by_cases hx : x none = 0
    · exact mem_image.mpr ⟨tailBits x,mem_univ _,by rw [← hx,put_tail]⟩
    · have zero : (x+z) none = 0 := by
        have : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a+b = 0 := by decide +kernel
        exact this _ _ hx ne
      exact mem_image.mpr ⟨tailBits (x+z),mem_univ _,by
        rw [← zero,put_tail,eval_add,hz,add_zero]⟩
  have e := (card_le_card a).trans (half_le M)
  rw [outputs_power,outputs_power,← pow_succ] at e
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) e

theorem rank_gt (h : confined M) : rank (inside M) < rank M := by
  have a : (inputsZero M).card ≤ (inputsZero (inside M)).card := by
    apply card_le_card_of_injOn tailBits
    · intro x hx
      have e := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [← tail_zero M (h _ e),e];rfl⟩
    · intro x hx y hy e
      exact vec_ext ((h _ (mem_filter.mp hx).2).trans (h _ (mem_filter.mp hy).2).symm) e
  have b := Nat.log_mono_right (b := 2) a
  have c := nullity M
  rw [Fintype.card_option] at c
  have d := nullity (inside M)
  omega

theorem border_rank (diag : ∀ i, M i i = 0) (symm : ∀ i j, M i j = M j i) :
    (confined M ↔ rank M = rank (inside M) + 2) ∧
    (¬confined M ↔ rank M = rank (inside M)) := by
  have a := rank_inside_le M
  have b := rank_le_two M
  obtain ⟨i,hi⟩ := even_rank diag symm
  obtain ⟨j,hj⟩ := even_rank (M := inside M) (fun i => diag (some i))
    (fun i j => symm (some i) (some j))
  by_cases h : confined M
  · have := rank_gt M h
    simp only [h,not_true_eq_false,true_iff,false_iff];omega
  · have := rank_le_one M h
    simp only [h,not_false_eq_true,true_iff,false_iff];omega

end MathResearch.Rigid.Edge
