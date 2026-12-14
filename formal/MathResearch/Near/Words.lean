import MathResearch.Near.Frame
import MathResearch.Skolem.Sets

/-!
# Reading a full packing as a perfect Skolem-type sequence
-/

namespace MathResearch.Near

open Skolem Finset

def lengths (n a b : ℕ) : Finset ℤ := Icc 1 (n : ℤ) \ {(a:ℤ),(b:ℤ)}

def solvable (n a b : ℕ) : Prop :=
  ∃ w : Word (n-2), Perfect w ∧ letters w = lengths n a b

theorem mem_lengths {n a b : ℕ} {d : ℤ} :
    d ∈ lengths n a b ↔ 1 ≤ d ∧ d ≤ (n:ℤ) ∧ d ≠ a ∧ d ≠ b := by
  simp only [lengths,Finset.mem_sdiff,mem_Icc,mem_insert,mem_singleton]
  tauto

theorem card_lengths {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    (lengths n a b).card = n-2 := by
  have sub : ({(a:ℤ),(b:ℤ)} : Finset ℤ) ⊆ Icc 1 (n:ℤ) := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rw [mem_Icc]
    omega
  rw [lengths,card_sdiff_of_subset sub,card_pair (by omega),Int.card_Icc]
  omega

theorem from_pack {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n)
    (exists_pack : Pack (board n) (want n a b)) : solvable n a b := by
  obtain ⟨w,hw⟩ := exists_pack
  have placed (d : ℤ) (hd : d ∈ lengths n a b) :
      ∃ i j : Pos (n-2), (j.val:ℤ)-i.val = d ∧ w i.val = d ∧ w j.val = d := by
    obtain ⟨u,v,x,y,g,h,t⟩ := hw d (mem_lengths.mp hd)
    rw [board,mem_within] at x y
    refine ⟨⟨u.toNat,by omega⟩,⟨v.toNat,by omega⟩,?_⟩
    simpa only [Int.toNat_of_nonneg x.1,Int.toNat_of_nonneg y.1] using And.intro g (And.intro h t)
  have good : lengths n a b ∈ sets (n-2) := by
    rw [mem_sets]
    refine ⟨?_,card_lengths ha hab hb⟩
    intro d hd
    obtain ⟨i,j,e,_⟩ := placed d hd
    have z := (mem_lengths.mp hd).1
    omega
  obtain ⟨d,hd⟩ := choose_list good
  rw [← hd] at good
  have pairs (i : Fin (n-2)) := placed (d i) (hd ▸ shape_mem d i)
  choose l r pair using pairs
  have read (i : Pos (n-2)) : w (Skolem.fromPairs l r i).val = d (slot i) := by
    cases i using pos_cases with
    | hl i => simpa using (pair i).2.1
    | hr i => simpa using (pair i).2.2
  have inj : Function.Injective (Skolem.fromPairs l r) := by
    intro i j e
    have t := distinct good ((read i).symm.trans
      ((congrArg (fun x : Pos (n-2) => w x.val) e).trans (read j)))
    have ne (k : Fin (n-2)) : l k ≠ r k := by
      have g := (pair k).1
      have z := ((mem_sets _).mp good).1 _ (shape_mem d k)
      intro u
      rw [u] at g
      omega
    cases i using pos_cases <;> cases j using pos_cases <;>
      simp only [from_left,from_right,slot_left,slot_right] at e t <;>
      subst_vars <;> first | rfl | exact (ne _ e).elim | exact (ne _ e.symm).elim
  let σ : Arrange (n-2) := Equiv.ofBijective (Skolem.fromPairs l r)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  have dist_eq : dist σ = d := by
    funext i
    change ((Skolem.fromPairs l r (right i)).val:ℤ) -
      (Skolem.fromPairs l r (left i)).val = _
    rw [from_left,from_right]
    exact (pair i).1
  have e := (mem_bucket _ _).mp (decode_mem good dist_eq)
  exact ⟨_,e.1,e.2.trans hd⟩

end MathResearch.Near
