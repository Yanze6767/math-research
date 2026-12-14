import MathResearch.Skolem.Mirror
import Mathlib.Data.Int.Interval

/-!
# Perfect Skolem-type sequences in the sense of Nordh (2005), Section 3
-/

namespace MathResearch.Skolem

open Finset

noncomputable section

abbrev Word (n : ℕ) := Pos n → Pos n
variable {n : ℕ}

/-- Read the letter at a position as an integer. -/
def atPos (w : Word n) (k : Pos n) : ℤ := (w k).val
def letters (w : Word n) := univ.image (atPos w)

/-- The two occurrences of x are exactly a and b, in this order and at distance x. -/
def occurs (w : Word n) (x : ℤ) (a b : Pos n) : Prop :=
  a < b ∧ (b.val:ℤ) - a.val = x ∧ ∀ k, atPos w k = x ↔ k = a ∨ k = b

def Perfect (w : Word n) : Prop := ∀ x ∈ letters w, ∃ a b, occurs w x a b

open Classical in
def sequences (n : ℕ) := univ.filter (@Perfect n)
def bucket (n : ℕ) (D : Finset ℤ) := (sequences n).filter (fun w => letters w = D)
def sets (n : ℕ) := (Ico (1:ℤ) (2*n)).powersetCard n

@[simp] theorem mem_sequences (w : Word n) : w ∈ sequences n ↔ Perfect w := by
  simp [sequences]
@[simp] theorem mem_bucket (w : Word n) (D : Finset ℤ) :
    w ∈ bucket n D ↔ Perfect w ∧ letters w = D := by simp [bucket]
@[simp] theorem mem_sets (D : Finset ℤ) :
    D ∈ sets n ↔ (∀ x ∈ D, 0 < x ∧ x < 2*(n:ℤ)) ∧ D.card = n := by
  rw [sets,mem_powersetCard]
  simp only [subset_iff,mem_Ico,Int.lt_iff_add_one_le,zero_add]

theorem letter_mem (w : Word n) (k : Pos n) : atPos w k ∈ letters w :=
  mem_image_of_mem _ (mem_univ k)

theorem occurs_unique {w : Word n} {x : ℤ} {a b c d : Pos n}
    (p : occurs w x a b) (q : occurs w x c d) : a = c ∧ b = d := by
  have ab := p.1
  have cd := q.1
  have u := (q.2.2 a).mp ((p.2.2 a).mpr (Or.inl rfl))
  have v := (q.2.2 b).mp ((p.2.2 b).mpr (Or.inr rfl))
  simp only [Fin.ext_iff,Fin.lt_def] at ab cd u v ⊢
  omega

theorem order {w : Word n} (h : Perfect w) : (letters w).card = n := by
  have t := card_eq_sum_card_image (atPos w) univ
  have e (x : ℤ) (hx : x ∈ letters w) : (univ.filter (fun k => atPos w k = x)).card = 2 := by
    obtain ⟨a,b,p⟩ := h x hx
    have s : univ.filter (fun k => atPos w k = x) = {a,b} := by
      ext k
      simp [p.2.2 k]
    rw [s,card_pair p.1.ne]
  change (univ : Finset (Pos n)).card = ∑ x ∈ letters w, _ at t
  rw [sum_congr rfl e,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  omega

theorem support_set {w : Word n} (h : Perfect w) : letters w ∈ sets n := by
  rw [mem_sets]
  refine ⟨fun x hx => ?_,order h⟩
  obtain ⟨a,b,u,v,_⟩ := h x hx
  rw [Fin.lt_def] at u
  omega

theorem split_count (n : ℕ) :
    (sequences n).card = ∑ D ∈ sets n, (bucket n D).card := by
  exact card_eq_sum_card_fiberwise (f := @letters n) (s := sequences n) (t := sets n)
    (fun _ hw => support_set ((mem_sequences _).mp hw))

end
end MathResearch.Skolem
