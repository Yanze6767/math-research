import MathResearch.Skolem.Slice

/-!
# Residues for two even lengths and for the all-odd set
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

def special (r s : Fin n) (i j : ℤ) := alter r s (2*i) (2*j)

theorem special_slots {r s : Fin n} (ne : r ≠ s) (i j : ℤ) :
    evenSlots (special r s i j) = {r,s} := by
  ext k
  simp only [mem_evenSlots,special,mem_insert,mem_singleton]
  by_cases hr : k = r
  · subst k
    rw [alter_left]
    omega
  by_cases hs : k = s
  · subst k
    rw [alter_right ne]
    omega
  rw [alter_other hr hs,oddList]
  omega

def contributes (a b i j : ℤ) : Prop := j < b ∧ (a = b-j+i ∨ a = Wave.fold (b-j) i)

instance decContributes (a b i j : ℤ) : Decidable (contributes a b i j) := by
  unfold contributes
  infer_instance

theorem cast_mod (x : ℤ) : (-2 : ZMod 4) * (x : ZMod 4) =
    if (x : Wave.F) = 1 then 2 else 0 := by
  have e : ((x : Wave.F) = 1) ↔ x % 2 = 1 := by
    rw [← Int.cast_one (R := Wave.F),ZMod.intCast_eq_intCast_iff]
    rfl
  simp only [e]
  rw [← ZMod.intCast_mod x 4]
  norm_num
  have t : (x % 4) % 2 = x % 2 := by omega
  have cases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rw [← t]
  rcases cases with h|h|h|h <;> rw [h] <;> decide +kernel

theorem two_lengths {r s : Fin n} {i j : ℤ} (hrs : r < s) (hi : 0 < i) (hij : i < j) :
    ((arrangements (special r s i j)).card : ZMod 4) =
      if contributes (label r) (label s) i j then 2 else 0 := by
  rw [two hrs (special_slots hrs.ne i j),cast_mod]
  change (if section2 r s i j = 1 then _ else _) = _
  rw [determined hrs i j (by omega)]
  have h1 : 0 < label r := by unfold label; omega
  have h2 : label r < label s := by unfold label; omega
  simp only [Wave.read_iff h1 h2 hi hij,contributes]

/-- For fixed differences, the sum of the squares of the displacements of
pair midpoints from the center is constant (up to a scale factor). -/
def offset (σ : Arrange n) (i : Fin n) : ℤ :=
  (σ (right i)).val + ((σ (left i)).val : ℤ) - ((2*n:ℕ) - (1:ℤ))

def energy (n : ℕ) :=
  (∑ k : Pos n, (2*(k.val:ℤ)^2 - 2*((2*n:ℕ) - (1:ℤ))*k.val)) +
  ∑ _ : Fin n, ((2*n:ℕ) - (1:ℤ))^2

theorem invariant (σ : Arrange n) :
    (∑ i, (offset σ i)^2) + (∑ i, (dist σ i)^2) = energy n := by
  rw [energy,← Equiv.sum_comp σ,sum_blocks,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold offset dist
  ring

theorem offset_nested (i : Fin n) : offset (nested n) i = 0 := by
  rw [offset,nested_left,nested_right]
  omega

theorem nested_unique {σ : Arrange n} (e : dist σ = oddList n) : σ = nested n := by
  have h := (invariant σ).trans (invariant (nested n)).symm
  rw [e,dist_nested] at h
  have z : ∑ i, (offset σ i)^2 = 0 := by simpa [offset_nested] using add_right_cancel h
  have all (i : Fin n) : offset σ i = 0 :=
    sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z i (mem_univ _))
  apply Equiv.ext
  intro k
  apply Fin.ext
  cases k using pos_cases with
  | hl i =>
    have u := all i
    have v := congrFun e i
    unfold offset at u
    simp only [dist,oddList] at v
    rw [nested_left]
    omega
  | hr i =>
    have u := all i
    have v := congrFun e i
    unfold offset at u
    simp only [dist,oddList] at v
    rw [nested_right]
    omega

theorem all_odd (n : ℕ) : (arrangements (oddList n)).card = 1 := by
  have e : arrangements (oddList n) = {nested n} := by
    ext σ
    rw [mem_singleton,mem_arrangements]
    exact ⟨nested_unique, fun h => h ▸ dist_nested n⟩
  rw [e,card_singleton]

end
end MathResearch.Skolem
