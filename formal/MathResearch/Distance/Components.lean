import MathResearch.Distance.Batch

/-!
# The connected components of all gapped pattern families
-/

namespace MathResearch.Distance.Pattern

variable {α : Type} {P : Family} {g : ℕ} {u v w : List α}

/-- An auxiliary word contributing minus one copy of each count modulo g. -/
def power (u : List α) : ℕ → List α
  | 0 => []
  | n+1 => u ++ power u n

variable [DecidableEq α]

theorem power_count (u : List α) (n : ℕ) (a : α) :
    (power u n).count a = n * u.count a := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power, ih, Nat.add_mul, Nat.add_comm]

def Divisible (g : ℕ) (u : List α) := ∀ a, g ∣ u.count a

/-- Apply batches of exactly g scattered letters until the word is empty.
    This works both for undirected paths and for genuine deletion sequences. -/
theorem clear_batches (R : List α → List α → Prop)
    (id : R [] []) (next : ∀ {a u v}, Scatter a g u v → R v [] → R u [])
    (hg : 0 < g) (h : Divisible g u) : R u [] := by
  induction u using (measure (@List.length α)).wf.induction with
  | h u ih =>
    cases u with
    | nil => exact id
    | cons a u =>
      have ha : 0 < (a :: u).count a := by simp
      obtain ⟨v,hv⟩ := Scatter.extract (Nat.le_of_dvd ha (h a))
      have hl := hv.length
      apply next hv
      apply ih v (by change v.length < (a :: u).length; omega)
      intro b
      have hb := h b
      rw [hv.count b] at hb
      split at hb
      · have hd := Nat.dvd_sub hb (Nat.dvd_refl g)
        simpa using hd
      · simpa using hb

theorem reach_empty (hg : Modulus P g) (hp : Active P) (h : Divisible g u) :
    Reach P u [] := by
  apply clear_batches (Reach P) (.refl _) _ hg.pos h
  exact fun hx rest => .trans (batch (hg.generated hp) hx) rest

theorem common_extension (hg : Modulus P g) (hp : Active P)
    (h : Congruent g u v) : Reach P u v := by
  let t := power u (g-1)
  have hu : Divisible g (t ++ u) := by
    intro a
    rw [List.count_append, power_count, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hg.pos]
    exact Nat.dvd_mul_right _ _
  have hv : Divisible g (v ++ t) := by
    intro a
    have hz := Nat.mod_eq_zero_of_dvd (hu a)
    rw [List.count_append, Nat.add_comm] at hz
    apply Nat.dvd_of_mod_eq_zero
    rw [List.count_append, ← Nat.add_mod_eq_add_mod_right _ (h a)]
    exact hz
  have h₁ : Reach P (v ++ t ++ u) u := by
    simpa using (reach_empty hg hp hv).surround [] u
  have h₂ : Reach P (v ++ t ++ u) v := by
    simpa [List.append_assoc] using (reach_empty hg hp hu).surround v []
  exact h₁.symm.trans h₂

/-- The full criterion, with no finiteness assumption on the family. -/
theorem components (hg : Modulus P g) (hp : Active P) :
    Reach P u v ↔ Congruent g u v :=
  ⟨fun h => h.congruent hg.common, common_extension hg hp⟩

theorem component_of_empty (hg : Modulus P g) (hp : Active P) :
    Reach P u [] ↔ Divisible g u := by
  refine ⟨fun h a => ?_, reach_empty hg hp⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using h.congruent hg.common a)

end MathResearch.Distance.Pattern
