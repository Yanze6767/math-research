import MathResearch.XRay.Basic

/-!
# A family of involutions of order four m plus one
-/

namespace MathResearch.XRay

open Finset

/-- Each outside index has a partner in the middle block. -/
def arm (m i j : ℕ) : Prop :=
  (i < m ∧ 2*i + j + 1 = 3*m) ∨ (3*m < i ∧ i ≤ 4*m ∧ 2*i + j = 9*m)

def linked (m i j : ℕ) := arm m i j ∨ arm m j i ∨ i = 3*m ∧ j = 3*m

theorem link_comm (m i j : ℕ) : linked m i j ↔ linked m j i := by
  unfold linked
  tauto

/-- In the middle block, alternate partners from the right and from the left. -/
def mate (m i : ℕ) :=
  if i < m then 3*m-1-2*i
  else if 3*m < i then 9*m-2*i
  else if i = 3*m then i
  else if (i-m)%2 = 0 then 4*m-(i-m)/2
  else m-1-(i-m)/2

theorem mate_bounded {m i : ℕ} (hi : i < 4*m+1) : mate m i < 4*m+1 := by
  unfold mate
  split_ifs <;> omega

theorem mate_linked {m i : ℕ} (hi : i < 4*m+1) : linked m i (mate m i) := by
  unfold mate linked arm
  split_ifs <;> omega

theorem mate_of_linked {m i j : ℕ} (h : linked m i j) : mate m i = j := by
  unfold linked arm at h
  unfold mate
  split_ifs <;> omega

abbrev Board (m : ℕ) := Fin (4*m+1)
def perm (m : ℕ) : Perm (4*m+1) :=
  have h (i : Board m) : mate m (mate m i.val) = i.val :=
    mate_of_linked ((link_comm _ _ _).mp (mate_linked i.isLt))
  let f := fun i : Board m => (⟨mate m i.val,mate_bounded i.isLt⟩ : Board m)
  ⟨f,f,fun i => Fin.ext (h i),fun i => Fin.ext (h i)⟩

@[simp] theorem perm_val {m : ℕ} (i : Board m) : (perm m i).val = mate m i.val := rfl

theorem perm_iff {m : ℕ} (i j : Board m) :
    perm m i = j ↔ linked m i.val j.val := by
  constructor
  · rintro rfl
    exact mate_linked i.isLt
  · exact fun e => Fin.ext (mate_of_linked e)

theorem involution {m : ℕ} (i : Board m) : perm m (perm m i) = i :=
  (perm m).left_inv i

theorem family_two :
    List.ofFn (fun i : Board 2 => (perm 2 i).val + 1) = [6,4,9,2,8,1,7,5,3] := by
  decide +kernel

end MathResearch.XRay
