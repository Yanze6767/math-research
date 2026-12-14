import MathResearch.Skolem.Bijection
import MathResearch.Skolem.Special

/-!
# Organizing the count by sets of lengths
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ} {D : Finset ℤ}

def odds (n : ℕ) := shape (oddList n)

theorem odd_strict {r s : Fin n} : oddList n r < oddList n s ↔ r < s := by
  unfold oddList
  omega

theorem odd_inj (n : ℕ) : Function.Injective (oddList n) := by
  intro a b h
  unfold oddList at h
  omega

theorem odds_mem (n : ℕ) : odds n ∈ sets n := by
  rw [mem_sets]
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    unfold oddList
    omega
  · rw [odds,shape,card_image_of_injective _ (odd_inj n),card_univ,Fintype.card_fin]

theorem bound_odd {x : ℤ} (hx : 0 < x ∧ x < 2*(n:ℤ)) : x ∉ odds n ↔ x % 2 = 0 := by
  constructor
  · intro h
    by_contra t
    have e : oddList n ⟨(x/2).toNat,by omega⟩ = x := by
      unfold oddList
      dsimp
      omega
    exact h (mem_image.mpr ⟨_,mem_univ _,e⟩)
  · intro u v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    unfold oddList at u
    omega

theorem choose_list (h : D ∈ sets n) : ∃ d : Index n, shape d = D := by
  let e := (equivFinOfCardEq ((mem_sets _).mp h).2).symm
  refine ⟨fun i => (e i).val, ?_⟩
  ext x
  simp only [shape,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,by rw [hi]⟩

theorem difference_shape {d : Index n} (h : shape d ∈ sets n) :
    shape d \ odds n = (evenSlots d).image d := by
  ext x
  simp only [mem_sdiff,shape,mem_image,mem_univ,true_and,mem_evenSlots]
  constructor
  · rintro ⟨⟨i,rfl⟩,t⟩
    exact ⟨i,(bound_odd (((mem_sets _).mp h).1 _ (shape_mem d i))).mp t,rfl⟩
  · rintro ⟨i,t,rfl⟩
    exact ⟨⟨i,rfl⟩,(bound_odd (((mem_sets _).mp h).1 _ (shape_mem d i))).mpr t⟩

theorem residue_zero (h : D ∈ sets n) (ho : D ≠ odds n) (he : (D \ odds n).card ≠ 2) :
    ((bucket n D).card : ZMod 4) = 0 := by
  obtain ⟨d,rfl⟩ := choose_list h
  rw [bucket_eq h]
  refine not_two ?_ ?_
  · have t : ¬shape d ⊆ odds n := fun sub => ho
      (eq_of_subset_of_card_le sub (by rw [((mem_sets _).mp h).2,
        ((mem_sets _).mp (odds_mem n)).2]))
    obtain ⟨x,hx,hno⟩ := not_subset.mp t
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,(bound_odd (((mem_sets _).mp h).1 _ (shape_mem d i))).mp hno⟩
  · rwa [difference_shape h,card_image_of_injective _ (distinct h)] at he

theorem odd_count (n : ℕ) : (bucket n (odds n)).card = 1 := by
  rw [odds,bucket_eq (odds_mem n),all_odd]

/-- One-based labels for the odd omissions and halves of the even replacements. -/
theorem special_valid {r s : Fin n} {i j : ℤ} (_hrs : r < s)
    (hi : 0 < i) (hij : i < j) (hj : j < (n:ℤ)) :
    shape (special r s i j) ∈ sets n := by
  rw [mem_sets]
  constructor
  · intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    unfold special alter oddList
    split_ifs <;> omega
  · have inj : Function.Injective (special r s i j) := by
      intro k l eq
      unfold special alter oddList at eq
      split_ifs at eq <;> omega
    rw [shape,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem odd_special {r s : Fin n} (i j : ℤ) (k : Fin n) :
    oddList n k ∈ shape (special r s i j) ↔ k ≠ r ∧ k ≠ s := by
  constructor
  · intro hx
    obtain ⟨l,_,h⟩ := mem_image.mp hx
    unfold special alter oddList at h
    split_ifs at h <;> omega
  · rintro ⟨u,v⟩
    exact mem_image.mpr ⟨k,mem_univ _,alter_other u v (2*i) (2*j)⟩

theorem special_missing {r s : Fin n} (i j : ℤ) :
    odds n \ shape (special r s i j) = {oddList n r,oddList n s} := by
  ext x
  rw [mem_sdiff]
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp u
    simp only [odd_special,not_and_or,not_not] at v
    rcases v with rfl | rfl <;> simp
  · simp only [mem_insert,mem_singleton]
    rintro (rfl | rfl) <;> exact ⟨shape_mem _ _,by simp [odd_special]⟩

theorem special_extra {r s : Fin n} (ne : r ≠ s) (i j : ℤ)
    (h : shape (special r s i j) ∈ sets n) :
    shape (special r s i j) \ odds n = {2*i,2*j} := by
  rw [difference_shape h,special_slots ne]
  simp [special,alter_right ne]

theorem sorted_two (h : D.card = 2) : ∃ a b, a < b ∧ D = {a,b} := by
  obtain ⟨a,b,u,e⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne u with t | t
  · exact ⟨a,b,t,e⟩
  · exact ⟨b,a,t,e.trans (pair_comm a b)⟩

theorem pair_unique {a b u v : ℤ} (h : a < b) (t : u < v)
    (eq : ({a,b} : Finset ℤ) = {u,v}) : a = u ∧ b = v := by
  have p : a ∈ ({u,v} : Finset ℤ) := by rw [← eq];simp
  have q : b ∈ ({u,v} : Finset ℤ) := by rw [← eq];simp
  simp only [mem_insert,mem_singleton] at p q
  omega

theorem as_special (h : D ∈ sets n) (he : (D \ odds n).card = 2) :
    ∃ (r s : Fin n) (i j : ℤ), r < s ∧ 0 < i ∧ i < j ∧ j < (n:ℤ) ∧
      D = shape (special r s i j) := by
  obtain ⟨x,y,hxy,extra⟩ := sorted_two he
  have missingCard : (odds n \ D).card = 2 :=
    (card_sdiff_comm (by rw [((mem_sets _).mp (odds_mem n)).2,((mem_sets _).mp h).2])).trans he
  obtain ⟨a,b,hab,missing⟩ := sorted_two missingCard
  have ha : a ∈ odds n := (mem_sdiff.mp (show a ∈ odds n \ D by rw [missing];simp)).1
  have hb : b ∈ odds n := (mem_sdiff.mp (show b ∈ odds n \ D by rw [missing];simp)).1
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp hb
  have hrs := odd_strict.mp hab
  have hx := mem_sdiff.mp (show x ∈ D \ odds n by rw [extra];simp)
  have hy := mem_sdiff.mp (show y ∈ D \ odds n by rw [extra];simp)
  have bx := ((mem_sets _).mp h).1 x hx.1
  have by' := ((mem_sets _).mp h).1 y hy.1
  have ux := (bound_odd bx).mp hx.2
  have uy := (bound_odd by').mp hy.2
  have v := special_valid hrs (show 0 < x/2 by omega) (show x/2 < y/2 by omega) (by omega)
  refine ⟨r,s,x/2,y/2,hrs,by omega,by omega,by omega,?_⟩
  have e : D \ odds n = shape (special r s (x/2) (y/2)) \ odds n := by
    rw [extra,special_extra hrs.ne _ _ v,show 2*(x/2) = x by omega,show 2*(y/2) = y by omega]
  have f : odds n \ D = odds n \ shape (special r s (x/2) (y/2)) := by
    rw [missing,special_missing]
  ext k
  have p := Finset.ext_iff.mp e k
  have q := Finset.ext_iff.mp f k
  simp only [mem_sdiff] at p q
  by_cases u : k ∈ odds n
  · simp only [u,true_and] at q
    exact not_iff_not.mp q
  · simpa [u] using p

end
end MathResearch.Skolem
