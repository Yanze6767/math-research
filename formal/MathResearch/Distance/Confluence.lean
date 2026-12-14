import MathResearch.Distance.Components

/-!
# Confluence in the sense of Nabergall, Definition 2.1.10
-/

namespace MathResearch.Distance.Pattern

variable {α : Type} {P : Family} {p : Shape} {g : ℕ} {u v w : List α}

/-- On a word reducible to the empty word, every finite reduction must
    leave another word reducible to the empty word. -/
def Confluent (P : Family) (α : Type) :=
  ∀ {u v : List α}, Reduces P u [] → Reduces P u v → Reduces P v []

theorem Reach.reduces_iff (h : Reach P u v) (hc : Confluent P α) :
    Reduces P u [] ↔ Reduces P v [] := by
  induction h with
  | refl => rfl
  | step h => exact ⟨fun hx => hc hx (.head h (.refl _)), .head h⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Reduces.reach (h : Reduces P u v) : Reach P u v := by
  induction h with
  | refl => exact .refl _
  | head h _ ih => exact .trans (.step h) ih

theorem single_cut (a : α) (p : Shape) (h : Scatter a p.length u v) :
    Cut (single a) p u v := by
  induction p generalizing u v with
  | nil => cases h; exact .done _
  | cons s p ih =>
    rw [List.length_cons] at h
    cases h with
    | take l h =>
      simpa [List.append_assoc] using Cut.slot s l (ih h)

theorem Modulus.min_length (hg : Modulus P g) (hp : P p) (hn : p ≠ []) :
    g ≤ p.length := by
  cases p with
  | nil => contradiction
  | cons a p =>
    have hl : mult (a :: p) a.1 ≤ (names (a :: p)).length := List.count_le_length
    have := (Nat.le_of_dvd (mult_first a p) (hg.common _ hp a.1)).trans hl
    simpa [names] using this

/-- At the minimum possible length all occurrences have the same
    underlying variable number. Reversal flags are unrestricted. -/
theorem Modulus.min_shape (hg : Modulus P g) (hp : P p) (he : p.length = g) :
    ∃ x, ∀ a ∈ p, a.1 = x := by
  have pos := hg.pos
  cases p with
  | nil => simp at he; omega
  | cons a p =>
    have hl : mult (a :: p) a.1 ≤ (names (a :: p)).length := List.count_le_length
    have hu := Nat.le_of_dvd (mult_first a p) (hg.common _ hp a.1)
    have hn : (names (a :: p)).length = g := by simpa [names] using he
    have eq : mult (a :: p) a.1 = (names (a :: p)).length := by omega
    exact ⟨a.1, fun b hb => (List.count_eq_length.mp eq b.1
      (List.mem_map.mpr ⟨b,hb,rfl⟩)).symm⟩

variable [DecidableEq α]

theorem divisible_reduces (hg : Modulus P g) (hp : P p) (he : p.length = g)
    (h : Divisible g u) : Reduces P u [] := by
  apply clear_batches (Reduces P) (.refl _) _ hg.pos h
  intro a u v hx rest
  have hn : p ≠ [] := by
    rintro rfl
    have := hg.pos
    simp at he
    omega
  rw [← he] at hx
  exact .head ⟨p,hp,hn,_,fun _ => by simp [single],single_cut a p hx⟩ rest

theorem confluent_of_short (hg : Modulus P g) (ha : Active P)
    (hp : P p) (he : p.length = g) : Confluent P α := by
  intro u v hu hv
  have hr := hv.reach.symm.trans hu.reach
  exact divisible_reduces hg hp he ((component_of_empty hg ha).mp hr)

theorem short_of_confluent [Nonempty α] (hg : Modulus P g) (ha : Active P)
    (hc : Confluent P α) : ∃ p, P p ∧ p.length = g := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let y := List.replicate g a
  have hy : Divisible g y := by
    intro b
    simp only [y, List.count_replicate]
    split <;> simp
  have hr := ((reach_empty hg ha hy).reduces_iff hc).mpr (.refl _)
  have hl : y.length = g := by simp [y]
  have hn : y ≠ [] := by
    intro hz
    have := hg.pos
    rw [hz, List.length_nil] at hl
    omega
  generalize y = z at hl hn hr
  cases hr with
  | refl => contradiction
  | head h _ =>
    obtain ⟨p,hp,hne,f,hf,hcut⟩ := h
    have hu := hcut.length_lower hf
    have hd := hg.min_length hp hne
    exact ⟨p,hp,by omega⟩

/-- This statement uses the thesis definition, not the Church–Rosser property. -/
theorem confluence_iff [Nonempty α] (hg : Modulus P g) (ha : Active P) :
    Confluent P α ↔ ∃ p, P p ∧ p.length = g := by
  refine ⟨short_of_confluent hg ha, ?_⟩
  rintro ⟨p,hp,he⟩
  exact confluent_of_short hg ha hp he

end MathResearch.Distance.Pattern
