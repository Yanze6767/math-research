import Mathlib.Data.Set.Lattice
import Mathlib.Data.Int.Basic

/-!
# Packing prescribed distances in sets of integer positions
-/

namespace MathResearch.Near

/-- Distinct labels get disjoint endpoints. We will count positions only
once, after all the blocks have been joined. -/
def Pack (P D : Set ℤ) : Prop :=
  ∃ w : ℤ → ℤ, ∀ d ∈ D, ∃ i j, i ∈ P ∧ j ∈ P ∧ j-i = d ∧ w i = d ∧ w j = d

def within (a b : ℤ) : Set ℤ := {i | a ≤ i ∧ i ≤ b}

@[simp] theorem mem_within {i a b : ℤ} : i ∈ within a b ↔ a ≤ i ∧ i ≤ b := Iff.rfl

variable {P Q D F : Set ℤ}

theorem Pack.empty (P : Set ℤ) : Pack P ∅ := ⟨id,fun _ h => False.elim h⟩

theorem Pack.mono (h : Pack P D) (sub : P ⊆ Q) (small : F ⊆ D) : Pack Q F := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,fun d hd => ?_⟩
  obtain ⟨i,j,a,b,g⟩ := hw d (small hd)
  exact ⟨i,j,sub a,sub b,g⟩

theorem Pack.single (i j : ℤ) : Pack {i,j} {j-i} := by
  refine ⟨fun _ => j-i, ?_⟩
  rintro d (rfl : d = j-i)
  exact ⟨i,j,by simp,by simp,rfl,rfl,rfl⟩

theorem Pack.join (u : Pack P D) (v : Pack Q F) (sep : ∀ i ∈ P, i ∉ Q) :
    Pack (P ∪ Q) (D ∪ F) := by
  classical
  obtain ⟨w,hw⟩ := u
  obtain ⟨z,hz⟩ := v
  refine ⟨fun i => if i ∈ P then w i else z i,?_⟩
  rintro d (hd|hd)
  · obtain ⟨i,j,a,b,g,x,y⟩ := hw d hd
    exact ⟨i,j,Or.inl a,Or.inl b,g,(if_pos a).trans x,(if_pos b).trans y⟩
  · obtain ⟨i,j,a,b,g,x,y⟩ := hz d hd
    exact ⟨i,j,Or.inr a,Or.inr b,g,(if_neg (fun e => sep i e a)).trans x,
      (if_neg (fun e => sep j e b)).trans y⟩

theorem Pack.shift (h : Pack P D) (t : ℤ) (mem : ∀ i ∈ P, t+i ∈ Q) : Pack Q D := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun i => w (i-t),fun d hd => ?_⟩
  obtain ⟨i,j,a,b,g,x,y⟩ := hw d hd
  exact ⟨t+i,t+j,mem _ a,mem _ b,by omega,by simpa only [show t+i-t = i by omega] using x,
    by simpa only [show t+j-t = j by omega] using y⟩

theorem Pack.flip (h : Pack P D) (t : ℤ) (mem : ∀ i ∈ P, t-i ∈ Q) : Pack Q D := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun i => w (t-i),fun d hd => ?_⟩
  obtain ⟨i,j,a,b,g,x,y⟩ := hw d hd
  exact ⟨t-j,t-i,mem _ b,mem _ a,by omega,by simpa only [show t-(t-j) = j by omega] using y,
    by simpa only [show t-(t-i) = i by omega] using x⟩

/-- Check a family of pairs indexed by a subtype or a list. -/
theorem fromPairs {ι : Type} (E : ι → Prop) (l r : ι → ℤ)
    (mem : ∀ i, E i → l i ∈ P ∧ r i ∈ P)
    (left : ∀ i, E i → ∀ j, E j → l i = l j → i = j)
    (right : ∀ i, E i → ∀ j, E j → r i = r j → i = j)
    (sep : ∀ i, E i → ∀ j, E j → l i ≠ r j)
    (hits : ∀ d ∈ D, ∃ i, E i ∧ r i - l i = d) : Pack P D := by
  classical
  let atx (x : ℤ) (i : ι) := E i ∧ (l i = x ∨ r i = x)
  let w := fun x : ℤ => if h : ∃ i, atx x i then
    r (Classical.choose h) - l (Classical.choose h) else 0
  have eq (i : ι) (hi : E i) (x : ℤ) (hx : l i = x ∨ r i = x) : w x = r i - l i := by
    let h : ∃ j, atx x j := ⟨i,hi,hx⟩
    have a := Classical.choose_spec h
    have e : Classical.choose h = i := by
      obtain ⟨hj,hj'⟩ := a
      rcases hj' with u|u <;> rcases hx with v|v
      · exact left _ hj _ hi (u.trans v.symm)
      · exact (sep _ hj _ hi (u.trans v.symm)).elim
      · exact (sep _ hi _ hj (v.trans u.symm)).elim
      · exact right _ hj _ hi (u.trans v.symm)
    dsimp only [w]
    rw [dif_pos h,e]
  refine ⟨w,fun d hd => ?_⟩
  obtain ⟨i,hi,rfl⟩ := hits d hd
  exact ⟨l i,r i,(mem i hi).1,(mem i hi).2,rfl,eq i hi _ (Or.inl rfl),eq i hi _ (Or.inr rfl)⟩

end MathResearch.Near
