import MathResearch.Distance.Progress

/-!
# A terminating decision procedure for quadratic equations
-/

namespace MathResearch.Distance

variable {α : Type}

/-- Number of strings of length at most n over an alphabet of size m. -/
def cap (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + m * cap m n

private def terms (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: l.flatMap (fun a => (terms l n).map (a :: ·))

private theorem length_constant {β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, h, Nat.add_mul, Nat.add_comm]

private theorem length_terms (l : List α) (n : ℕ) :
    (terms l n).length = cap l.length n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, cap, List.length_cons, length_constant _ _ (cap l.length n)
      (by intro a; rw [List.length_map, ih]), Nat.add_comm]

private theorem terms_mem {l w : List α} {n : ℕ} (hl : w.length ≤ n)
    (ha : ∀ a ∈ w, a ∈ l) : w ∈ terms l n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa using hl
    simp [this, terms]
  | succ n ih =>
    cases w with
    | nil => simp [terms]
    | cons a w =>
      rw [terms, List.mem_cons]
      apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨a, ha a (by simp), List.mem_map.mpr ⟨w, ih ?_ ?_, rfl⟩⟩
      · simpa using hl
      · exact fun b hb => ha b (by simp [hb])

def fuel (e : Equation α) :=
  cap (size e) (size e) * cap (size e) (size e)

variable [DecidableEq α]

/-- This set is needed in the proof only. The search uses its numerical bound. -/
private theorem finite_residuals (e : Equation α) :
    ∃ s : Finset (Equation α), s.card ≤ fuel e ∧ ∀ f, Below f e → f ∈ s := by
  let l := terms (e.1 ++ e.2) (size e)
  let all := l.flatMap (fun a => l.map (a, ·))
  refine ⟨all.toFinset, (List.toFinset_card_le all).trans ?_, ?_⟩
  · have hl : l.length = cap (size e) (size e) := by
      simp [l, length_terms, size]
    unfold all fuel
    rw [length_constant _ _ l.length (by intro a; rw [List.length_map]), hl]
  · intro f h
    have hs : ∀ a ∈ f.1 ++ f.2, a ∈ e.1 ++ e.2 := by
      intro a ha
      have h₁ := List.count_pos_iff.mpr ha
      apply List.count_pos_iff.mp
      rw [List.count_append] at h₁ ⊢
      exact h₁.trans_le (h.2 a)
    have hl := h.1
    change f.1.length + f.2.length ≤ size e at hl
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    refine ⟨f.1, terms_mem (by omega) (fun a ha => hs a (by simp [ha])),
      List.mem_map.mpr ⟨f.2, terms_mem (by omega) (fun a ha => hs a (by simp [ha])), rfl⟩⟩

/-- Search depth first. The list forbids revisiting an ancestor in the same branch. -/
def go : ℕ → List (Equation α) → Equation α → Bool
  | 0, _, e => decide (e = ([], []))
  | n+1, seen, e =>
    if e = ([], []) then true
    else if e ∈ seen then false
    else (next e).any (go n (e :: seen))

theorem go_sound {n : ℕ} {seen : List (Equation α)} {e : Equation α}
    (h : go n seen e = true) : Solvable e := by
  induction n generalizing seen e with
  | zero =>
    simp [go] at h
    subst e
    exact ⟨fun _ => [], rfl⟩
  | succ n ih =>
    by_cases he : e = ([], [])
    · subst e
      exact ⟨fun _ => [], rfl⟩
    rw [go, if_neg he] at h
    split at h
    · contradiction
    obtain ⟨f,hf,ht⟩ := List.any_eq_true.mp h
    exact (next_safe hf).1 (ih ht)

omit [DecidableEq α] in
private theorem least_cost {e : Equation α} (h : Solvable e) :
    ∃ σ, Holds e σ ∧ ∀ τ, Holds e τ → cost e σ ≤ cost e τ := by
  classical
  have hex : ∃ n, ∃ σ, Holds e σ ∧ cost e σ = n := by
    obtain ⟨σ,hs⟩ := h
    exact ⟨_,σ,hs,rfl⟩
  obtain ⟨σ,hs,hc⟩ := Nat.find_spec hex
  exact ⟨σ,hs,fun τ ht => hc ▸ Nat.find_min' hex ⟨τ, ht, rfl⟩⟩

theorem go_complete {n : ℕ} {s : Finset (Equation α)} {seen : List (Equation α)}
    {e : Equation α} {σ : Env α} (q : Quadratic e) (h : Holds e σ)
    (card : s.card ≤ n)
    (available : ∀ f, Below f e → ∀ τ, Holds f τ → cost f τ ≤ cost e σ →
      f ∈ s ∧ f ∉ seen) : go n seen e = true := by
  induction n generalizing s seen e σ with
  | zero =>
    have he := (available e (Below.refl e) _ h le_rfl).1
    have hc := Finset.card_pos.mpr ⟨e, he⟩
    omega
  | succ n ih =>
    rw [go]
    split
    · rfl
    rename_i hn
    have ⟨hm,hu⟩ := available e (Below.refl e) _ h le_rfl
    rw [if_neg hu]
    obtain ⟨τ,ht,hmin⟩ := least_cost (e := e) ⟨σ,h⟩
    obtain ⟨f,hf,ρ,hr,hc⟩ := progress q ht hn
    have hfe := (next_safe hf).2 q
    apply List.any_eq_true.mpr
    refine ⟨f,hf,ih (s := s.erase e) (hfe.quadratic q) hr ?_ ?_⟩
    · rw [Finset.card_erase_of_mem hm]
      omega
    · intro g hg ν hv hv'
      have lt := hv'.trans_lt hc
      have ne : g ≠ e := by
        rintro rfl
        exact (Nat.not_le_of_lt lt) (hmin ν hv)
      have ⟨hin,hout⟩ := available g (hg.trans hfe) ν hv (lt.le.trans (hmin σ h))
      exact ⟨Finset.mem_erase.mpr ⟨ne,hin⟩, by simp [ne,hout]⟩

def decideEqn (e : Equation α) := go (fuel e) [] e

/-- The decision procedure is a total Boolean function. No bound on the
    lengths of the variables' values is taken as input. -/
theorem decideEqn_iff {e : Equation α} (q : Quadratic e) :
    decideEqn e = true ↔ Solvable e := by
  refine ⟨go_sound, ?_⟩
  rintro ⟨σ,h⟩
  obtain ⟨s,hs,hex⟩ := finite_residuals e
  exact go_complete q h hs (fun f hf _ _ _ => ⟨hex f hf, by simp⟩)

end MathResearch.Distance
