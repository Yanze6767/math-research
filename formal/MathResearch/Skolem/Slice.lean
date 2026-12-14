import MathResearch.Skolem.Minor
import MathResearch.Skolem.Parity

/-!
# The coefficient equation after fixing the positive odd distances
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

theorem step_left (r s : Fin n) (x y c : ℤ) :
    alter r s x y + axis r c = alter r s (x+c) y := by
  funext k
  by_cases e : k = r <;> simp [alter,axis,e]

theorem step_right {r s : Fin n} (ne : r ≠ s) (x y c : ℤ) :
    alter r s x y + axis s c = alter r s x (y+c) := by
  funext k
  by_cases e : k = s
  · simp [e,alter,ne.symm]
  · simp [alter,axis,e]

theorem shift_left (r s : Fin n) (x y c : ℤ) :
    alter r s x y - axis r c = alter r s (x-c) y := by
  simpa [sub_eq_add_neg] using step_left r s x y (-c)

theorem shift_right {r s : Fin n} (ne : r ≠ s) (x y c : ℤ) :
    alter r s x y - axis s c = alter r s x (y-c) := by
  simpa [sub_eq_add_neg] using step_right ne x y (-c)

def section2 (r s : Fin n) : Wave.Plane :=
  fun i j => (Q (r,s) (alter r s (2*i) (2*j)) : ℤ)

theorem bounded {r s : Fin n} (ne : r ≠ s) : Wave.Bounded (section2 r s) := by
  let p : Index n →₀ ℤ := Q (r,s)
  obtain ⟨a,ha⟩ := (p.support.finite_toSet.image (fun d => d s)).bddAbove
  refine ⟨max a 0 + 1, fun i j h => ?_⟩
  have hz : p (alter r s (2*i) (2*j)) = 0 := by
    by_contra hne
    have t : alter r s (2*i) (2*j) s ≤ a :=
      ha (Set.mem_image_of_mem _ (show _ ∈ (p.support : Set (Index n)) from
        Finsupp.mem_support_iff.mpr hne))
    rw [alter_right ne] at t
    omega
  change ((p _ : ℤ) : Wave.F) = _
  rw [hz,Int.cast_zero]

theorem neg_two (u : Wave.F) : -u = u := neg_eq_iff_add_eq_zero.mpr (Wave.twice u)

theorem sub_two (u v : Wave.F) : u - v = u + v := by rw [sub_eq_add_neg,neg_two]

theorem step_section {r s : Fin n} (ne : r ≠ s) (i j : ℤ) :
    Wave.step (section2 r s) i j =
      (((B (r,s) * Q (r,s)) (alter r s (2*i) (2*j)) : ℤ) : Wave.F) := by
  simp only [Wave.step,section2,B,sub_mul,V,cf_sub,cf_symm,shift_right ne,step_right ne,
    shift_left,step_left,Int.cast_sub,Int.cast_add,mul_sub,mul_add,mul_one,sub_two]

theorem weight_step (r : Fin n) (i : ℤ) :
    weight r (2*i-1) + weight r (2*i+1) = Wave.source (label r) i := by
  have a : 2*i-1 = oddList n r ↔ i = label r := by unfold label oddList; omega
  have b : 2*i-1 = -oddList n r ↔ i = -(label r - 1) := by unfold label oddList; omega
  have c : 2*i+1 = oddList n r ↔ i = label r - 1 := by unfold label oddList; omega
  have d : 2*i+1 = -oddList n r ↔ i = -label r := by unfold label oddList; omega
  simp only [weight,difference,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,a,b,c,d,
    Wave.source,Wave.pulse,Wave.hit,sub_two]
  ac_rfl

theorem forcing {r s : Fin n} (ne : r ≠ s) (i j : ℤ) :
    (((U r * U s * full n) (alter r s (2*i) (2*j)) : ℤ) : Wave.F) =
    Wave.source (label r) i * Wave.source (label s) j +
    Wave.source (label s) i * Wave.source (label r) j := by
  rw [mul_assoc,U,U,cf_symm,shift_left,step_left,cf_symm,cf_symm,shift_right ne,
    shift_right ne,step_right ne,step_right ne]
  simp only [Int.cast_add,minor ne,← weight_step,mul_add,add_mul]
  ac_rfl

theorem determined {r s : Fin n} (hrs : r < s) (i j : ℤ) (hj : 0 ≤ j) :
    section2 r s i j = Wave.solution (label r) (label s) i j := by
  refine Wave.resolve (by unfold label; omega) (by unfold label; omega) (bounded hrs.ne)
    (fun x y _ => ?_) i j hj
  rw [step_section hrs.ne,restore ((mem_pairs _ _).mpr hrs)]
  exact forcing hrs.ne x y

end
end MathResearch.Skolem
