import MathResearch.Skolem.Sets

/-!
# Exactly two choices for every increasing triple
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ}

abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
def triples (n : ℕ) :=
  univ.filter (fun t : Triple n => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

@[simp] theorem mem_triples (u v s : Fin n) : (u,v,s) ∈ triples n ↔ u < v ∧ v < s := by
  simp [triples]

theorem triples_card (n : ℕ) : (triples n).card = n.choose 3 := by
  have size : ((univ : Finset (Fin n)).powersetCard 3).card = n.choose 3 := by simp
  rw [← size]
  refine card_bij (fun t _ => {t.1,t.2.1,t.2.2}) ?_ ?_ ?_
  · rintro ⟨i,j,k⟩ ht
    obtain ⟨u,v⟩ := (mem_triples _ _ _).mp ht
    rw [mem_powersetCard]
    exact ⟨subset_univ _,card_eq_three.mpr ⟨i,j,k,u.ne,(u.trans v).ne,v.ne,rfl⟩⟩
  · rintro ⟨i,j,k⟩ ht ⟨a,b,c⟩ hu e
    obtain ⟨u,v⟩ := (mem_triples _ _ _).mp ht
    obtain ⟨w,x⟩ := (mem_triples _ _ _).mp hu
    change ({i,j,k} : Finset (Fin n)) = {a,b,c} at e
    have h₁ : i ∈ ({a,b,c} : Finset (Fin n)) := by rw [← e];simp
    have h₂ : j ∈ ({a,b,c} : Finset (Fin n)) := by rw [← e];simp
    have h₃ : k ∈ ({a,b,c} : Finset (Fin n)) := by rw [← e];simp
    simp only [mem_insert,mem_singleton] at h₁ h₂ h₃
    simp only [Prod.mk.injEq]
    omega
  · intro t ht
    have h := (mem_powersetCard.mp ht).2
    let f := t.orderEmbOfFin h
    have u : f 0 < f 1 := f.strictMono (by decide)
    have v : f 1 < f 2 := f.strictMono (by decide)
    refine ⟨(f 0,f 1,f 2),(mem_triples _ _ _).mpr ⟨u,v⟩,?_⟩
    refine eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> exact orderEmbOfFin_mem t h _
    · have e : ({f 0,f 1,f 2} : Finset (Fin n)).card = 3 :=
        card_eq_three.mpr ⟨_,_,_,u.ne,(u.trans v).ne,v.ne,rfl⟩
      exact le_of_eq (h.trans e.symm)

theorem label_lt {u v : Fin n} : label u < label v ↔ u < v := by unfold label;omega
theorem label_inj : Function.Injective (@label n) := by
  intro u v e
  unfold label at e
  omega
theorem label_pos (u : Fin n) : 0 < label u := by unfold label;omega
theorem label_le (u : Fin n) : label u ≤ (n:ℤ) := by unfold label;omega

theorem realize_label {a : ℤ} (ha : 0 < a) (hn : a ≤ (n:ℤ)) :
    ∃ r : Fin n, label r = a := by
  refine ⟨⟨(a-1).toNat,by omega⟩,?_⟩
  unfold label
  dsimp
  omega

def choices (t : Triple n) := univ.filter (fun r : Fin n =>
  r < t.2.2 ∧ contributes (label r) (label t.2.2) (label t.1) (label t.2.1))

theorem choices_card (t : Triple n) (h : t ∈ triples n) : (choices t).card = 2 := by
  obtain ⟨u,v,s⟩ := t
  obtain ⟨hu,hv⟩ := (mem_triples _ _ _).mp h
  have i := label_pos u
  have j := label_lt.mpr hu
  have b := label_lt.mpr hv
  have m := label_le s
  have f := Wave.fold_bounds (show 0 < label s - label v by omega) i
  obtain ⟨r,hr⟩ := realize_label (show 0 < label s - label v + label u by omega)
    (show label s - label v + label u ≤ (n:ℤ) by omega)
  obtain ⟨q,hq⟩ := realize_label f.1 (show _ ≤ (n:ℤ) by omega)
  have ne : q ≠ r := by intro e; rw [e] at hq; omega
  have lt : r < s := label_lt.mp (by omega)
  have lt' : q < s := label_lt.mp (by omega)
  refine card_eq_two.mpr ⟨q,r,ne,?_⟩
  ext k
  simp only [choices,mem_filter,mem_univ,true_and,contributes,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,_,e|e⟩
    · exact Or.inr (label_inj (e.trans hr.symm))
    · exact Or.inl (label_inj (e.trans hq.symm))
  · rintro (rfl | rfl)
    · exact ⟨lt',b,Or.inr hq⟩
    · exact ⟨lt,b,Or.inl hr⟩

abbrev Param (n : ℕ) := (_ : Triple n) × Fin n
def parameters (n : ℕ) : Finset (Param n) := (triples n).sigma choices

theorem mem_parameters (u v r s : Fin n) :
    ⟨(u,v,s),r⟩ ∈ parameters n ↔ u < v ∧ v < s ∧ r < s ∧
      contributes (label r) (label s) (label u) (label v) := by
  simp [parameters,choices,and_assoc]

theorem parameters_card (n : ℕ) : (parameters n).card = 2*n.choose 3 := by
  rw [parameters,card_sigma,sum_congr rfl choices_card,sum_const,smul_eq_mul,triples_card,mul_comm]

end
end MathResearch.Skolem
