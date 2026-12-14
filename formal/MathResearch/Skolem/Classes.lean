import MathResearch.Skolem.Triples

/-!
# The distance sets with residue two
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ} {D : Finset ℤ}

def encode (p : Param n) := shape (special p.2 p.1.2.2 (label p.1.1) (label p.1.2.1))

def exceptional (n : ℕ) := (parameters n).image encode

theorem encoded_shape {u v r s : Fin n} (h : u < v) (lt : v < s) (hrs : r < s) :
    shape (special r s (label u) (label v)) ∈ sets n :=
  special_valid hrs (label_pos u) (label_lt.mpr h) ((label_lt.mpr lt).trans_le (label_le s))

theorem encoded_valid {p : Param n} (hp : p ∈ parameters n) :
    encode p ∈ sets n ∧ encode p ≠ odds n ∧ ((bucket n (encode p)).card : ZMod 4) = 2 := by
  obtain ⟨⟨u,v,s⟩,r⟩ := p
  obtain ⟨h,lt,hrs,good⟩ := (mem_parameters _ _ _ _).mp hp
  have valid := encoded_shape h lt hrs
  refine ⟨valid,?_,?_⟩
  · intro e
    change shape (special r s (label u) (label v)) = odds n at e
    have t : oddList n r ∈ shape (special r s (label u) (label v)) :=
      e.symm ▸ (show oddList n r ∈ odds n from shape_mem _ _)
    simp [odd_special] at t
  · change ((bucket n (shape (special r s (label u) (label v)))).card : ZMod 4) = 2
    rw [bucket_eq valid,two_lengths hrs (label_pos u) (label_lt.mpr h),if_pos good]

theorem encode_inj : Set.InjOn (@encode n) (parameters n) := by
  rintro ⟨⟨u,v,s⟩,r⟩ h ⟨⟨i,j,b⟩,a⟩ k e
  obtain ⟨hu,hv,hrs,_⟩ := (mem_parameters _ _ _ _).mp h
  obtain ⟨hi,hj,hab,_⟩ := (mem_parameters _ _ _ _).mp k
  change shape (special r s (label u) (label v)) = shape (special a b (label i) (label j)) at e
  have eq := congrArg (fun d => odds n \ d) e
  dsimp only at eq
  rw [special_missing,special_missing] at eq
  obtain ⟨x,y⟩ := pair_unique (odd_strict.mpr hrs) (odd_strict.mpr hab) eq
  have p := congrArg (fun d => d \ odds n) e
  dsimp only at p
  rw [special_extra hrs.ne _ _ (encoded_shape hu hv hrs),
    special_extra hab.ne _ _ (encoded_shape hi hj hab)] at p
  have w := label_lt.mpr hu
  have z := label_lt.mpr hi
  obtain ⟨m,l⟩ := pair_unique (by omega) (by omega) p
  have x' := odd_inj n x
  have y' := odd_inj n y
  have m' := label_inj (show label u = label i by omega)
  have l' := label_inj (show label v = label j by omega)
  rw [x',y',m',l']

theorem exceptional_card (n : ℕ) : (exceptional n).card = 2*n.choose 3 := by
  rw [exceptional,card_image_iff.mpr encode_inj,parameters_card]

theorem exceptional_spec (h : D ∈ exceptional n) :
    D ∈ sets n ∧ D ≠ odds n ∧ ((bucket n D).card : ZMod 4) = 2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact encoded_valid hp

theorem contributes_mem {r s : Fin n} {i j : ℤ} (hrs : r < s)
    (hi : 0 < i) (hij : i < j) (hc : contributes (label r) (label s) i j) :
    shape (special r s i j) ∈ exceptional n := by
  have less := hc.1
  have bound := label_le s
  obtain ⟨u,rfl⟩ := realize_label hi (show i ≤ (n:ℤ) by omega)
  obtain ⟨v,rfl⟩ := realize_label (show 0 < j by omega) (show j ≤ (n:ℤ) by omega)
  exact mem_image.mpr ⟨⟨(u,v,s),r⟩,(mem_parameters _ _ _ _).mpr
    ⟨label_lt.mp hij,label_lt.mp less,hrs,hc⟩,rfl⟩

theorem remaining_zero (h : D ∈ sets n) (ho : D ≠ odds n) (he : D ∉ exceptional n) :
    ((bucket n D).card : ZMod 4) = 0 := by
  by_cases t : (D \ odds n).card = 2
  · obtain ⟨r,s,i,j,hrs,hi,hij,_,rfl⟩ := as_special h t
    rw [bucket_eq h,two_lengths hrs hi hij,if_neg]
    exact fun c => he (contributes_mem hrs hi hij c)
  · exact residue_zero h ho t

end
end MathResearch.Skolem
