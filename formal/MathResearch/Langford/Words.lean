import MathResearch.Near.Necessary

/-!
# Near-Langford sequences, placements and words
-/

namespace MathResearch.Langford

open Skolem Finset Near

/-- Remove the distance at offset r. The two endpoints give ordinary Langford sequences. -/
def lengths (a n r : ℕ) : Finset ℤ :=
  (Icc (a:ℤ) (a+n)).erase ((a:ℤ)+r)

def existsWord (a n r : ℕ) : Prop :=
  ∃ w : Word n, Perfect w ∧ letters w = lengths a n r

def place (a n r : ℕ) : Prop :=
  Pack (within 0 (2*(n:ℤ)-1)) {d | (a:ℤ) ≤ d ∧ d ≤ (a:ℤ)+n ∧ d ≠ (a:ℤ)+r}

def parity (a n r : ℕ) : Prop :=
  r%2 = ((if n%2 = 0 then 0 else a) + n/2)%2

def density (a n r : ℕ) : Prop :=
  2*a < n ∨ (2*a = n ∧ a ≤ r) ∨ (2*a = n+1 ∧ r = n)

variable {a n r : ℕ}

theorem mem_lengths {d : ℤ} :
    d ∈ lengths a n r ↔ (a:ℤ) ≤ d ∧ d ≤ (a:ℤ)+n ∧ d ≠ (a:ℤ)+r := by
  simp only [lengths,mem_erase,mem_Icc]
  tauto

theorem card_lengths (hr : r ≤ n) : (lengths a n r).card = n := by
  rw [lengths,card_erase_of_mem (mem_Icc.mpr (by omega)),Int.card_Icc]
  omega

/-- As in Near.from_pack, cardinality forces all positions to belong to pairs. -/
theorem read_word (ha : 0 < a) (hr : r ≤ n)
    (exists_pack : place a n r) : existsWord a n r := by
  obtain ⟨w,hw⟩ := exists_pack
  have placed (d : ℤ) (hd : d ∈ lengths a n r) :
      ∃ i j : Pos n, (j.val:ℤ)-i.val = d ∧ w i.val = d ∧ w j.val = d := by
    obtain ⟨u,v,x,y,g,h,t⟩ := hw d (mem_lengths.mp hd)
    rw [Near.mem_within] at x y
    refine ⟨⟨u.toNat,by omega⟩,⟨v.toNat,by omega⟩,?_⟩
    simpa only [Int.toNat_of_nonneg x.1,Int.toNat_of_nonneg y.1] using And.intro g (And.intro h t)
  have good : lengths a n r ∈ sets n := by
    rw [mem_sets]
    refine ⟨?_,card_lengths hr⟩
    intro d hd
    obtain ⟨i,j,e,_⟩ := placed d hd
    have z := (mem_lengths.mp hd).1
    omega
  obtain ⟨d,hd⟩ := choose_list good
  rw [← hd] at good
  have pairs (i : Fin n) := placed (d i) (hd ▸ shape_mem d i)
  choose l r pair using pairs
  have read (i : Pos n) : w (Skolem.fromPairs l r i).val = d (slot i) := by
    cases i using pos_cases with
    | hl i => simpa using (pair i).2.1
    | hr i => simpa using (pair i).2.2
  have inj : Function.Injective (Skolem.fromPairs l r) := by
    intro i j e
    have t := distinct good ((read i).symm.trans
      ((congrArg (fun x : Pos n => w x.val) e).trans (read j)))
    have ne (k : Fin n) : l k ≠ r k := by
      have g := (pair k).1
      have z := ((mem_sets _).mp good).1 _ (shape_mem d k)
      intro u
      rw [u] at g
      omega
    cases i using pos_cases <;> cases j using pos_cases <;>
      simp only [from_left,from_right,slot_left,slot_right] at e t <;>
      subst_vars <;> first | rfl | exact (ne _ e).elim | exact (ne _ e.symm).elim
  let σ : Arrange n := Equiv.ofBijective (Skolem.fromPairs l r)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  have dist_eq : dist σ = d := by
    funext i
    change ((Skolem.fromPairs l r (right i)).val:ℤ) -
      (Skolem.fromPairs l r (left i)).val = _
    rw [from_left,from_right]
    exact (pair i).1
  have e := (mem_bucket _ _).mp (decode_mem good dist_eq)
  exact ⟨_,e.1,e.2.trans hd⟩

end MathResearch.Langford
