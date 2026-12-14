import Mathlib.Data.Fintype.BigOperators
import MathResearch.Distance.Components

/-!
# Counting the connected components on a finite or infinite alphabet
-/

namespace MathResearch.Distance.Pattern

variable {P : Family} {g : ℕ} {α : Type}

def words (P : Family) (α : Type) : Setoid (List α) where
  r := Reach P
  iseqv := ⟨Reach.refl, Reach.symm, Reach.trans⟩

abbrev Classes (P : Family) (α : Type) := Quotient (words P α)

def classOf (P : Family) (u : List α) : Classes P α := Quotient.mk _ u

theorem class_eq {u v : List α} : classOf P u = classOf P v ↔ Reach P u v :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (words P α) u v h⟩

variable [DecidableEq α]

theorem infinite_classes [Infinite α] (hg : Modulus P g) (h : 1 < g) :
    Infinite (Classes P α) := by
  refine Infinite.of_injective (fun a : α => classOf P [a]) ?_
  intro a b hab
  have he := (class_eq.mp hab).congruent hg.common a
  by_contra hne
  simp [List.count_cons_of_ne (Ne.symm hne), Nat.mod_eq_of_lt h] at he

def residues (hg : Modulus P g) (u : List α) : α → Fin g :=
  fun a => ⟨u.count a % g, Nat.mod_lt _ hg.pos⟩

theorem residues_eq (hg : Modulus P g) (ha : Active P) {u v : List α} :
    residues hg u = residues hg v ↔ Reach P u v := by
  rw [components hg ha]
  exact ⟨fun h a => congrArg Fin.val (congrFun h a), fun h => funext (fun a => Fin.ext (h a))⟩

private theorem representative_count (f : α → Fin g) (l : List α) (hl : l.Nodup) (a : α) :
    (l.flatMap (fun b => List.replicate (f b).val b)).count a =
    if a ∈ l then (f a).val else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    by_cases he : b = a
    · subst b
      simp [ih ht, hn]
    · simp [List.count_replicate, ih ht, he, Ne.symm he]

variable [Fintype α]

noncomputable def representative (f : α → Fin g) :=
  Finset.univ.toList.flatMap (fun b => List.replicate (f b).val b)

theorem residues_rep (hg : Modulus P g) (f : α → Fin g) :
    residues hg (representative f) = f := by
  funext a
  apply Fin.ext
  simp [residues, representative, representative_count _ _ (Finset.nodup_toList _),
    Nat.mod_eq_of_lt (f a).isLt]

noncomputable def residueEquiv (hg : Modulus P g) (ha : Active P) :
    Classes P α ≃ (α → Fin g) where
  toFun := Quotient.lift (residues hg) (fun _ _ h => (residues_eq hg ha).mpr h)
  invFun f := classOf P (representative f)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ u =>
      exact class_eq.mpr ((residues_eq hg ha).mp (residues_rep hg (residues hg u)))
  right_inv := residues_rep hg

theorem class_count (P : Family) (α : Type) [DecidableEq α] [Fintype α]
    (hg : Modulus P g) (ha : Active P) :
    ∃ _ : Fintype (Classes P α), Fintype.card (Classes P α) = g ^ Fintype.card α := by
  let e : Classes P α ≃ (α → Fin g) := residueEquiv hg ha
  letI := Fintype.ofEquiv _ e.symm
  exact ⟨inferInstance, by rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]⟩

end MathResearch.Distance.Pattern
