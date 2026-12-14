import MathResearch.Distance.Encode

/-!
# An exact distance function for Nabergall's Conjecture 2.2.9
-/

namespace MathResearch.Distance

/-!
L. Nabergall, *Patterns in Words Related to DNA Rearrangements*, 2017,
Definitions 2.1.7, 2.2.1–2.2.2 and Conjecture 2.2.9. The finite search
limit uses the parity construction of Lemma 2.2.6 in a direct form.
-/

variable {α : Type} [DecidableEq α] {u v : List α} {k : ℕ}

def Parity (u v : List α) := ∀ a, u.count a % 2 = v.count a % 2

theorem delete_parity (h : Delete u v) : Parity u v := by
  obtain ⟨l,x,b,r,_,rfl,rfl⟩ := h
  intro a
  simp only [List.count_append]
  omega

theorem walk_parity (h : Walk k u v) : Parity u v := by
  induction h with
  | nil => intro a; rfl
  | step h _ ih =>
    intro a
    rcases h with h | h
    · exact (delete_parity h a).trans (ih a)
    · exact (delete_parity h a).symm.trans (ih a)

/-- Clear a suffix by deleting two equal letters at a time. -/
theorem clear_even (p w : List α) (h : ∀ a, w.count a % 2 = 0) :
    Walk (w.length / 2) (p ++ w) p := by
  cases w with
  | nil => simpa using Walk.nil p
  | cons a w =>
    have ha := h a
    rw [List.count_cons_self] at ha
    have hw : a ∈ w := List.count_pos_iff.mp (by omega)
    obtain ⟨b,r,rfl⟩ := List.append_of_mem hw
    have hb : ∀ c, (b ++ r).count c % 2 = 0 := by
      intro c
      specialize h c
      simp only [List.count_cons, List.count_append] at h ⊢
      omega
    have hn : (a :: (b ++ a :: r)).length / 2 = (b ++ r).length / 2 + 1 := by
      simp only [List.length_cons, List.length_append]
      omega
    rw [hn]
    exact .step (Or.inl ⟨p,[a],b,r,by simp,by simp [List.append_assoc],
      by simp [List.append_assoc]⟩) (clear_even p (b ++ r) hb)
termination_by w.length
decreasing_by
  simp_all only [List.length_append, List.length_cons]
  omega

def bound (u v : List α) := (u.length + v.length) / 2 + 1

theorem parity_within (h : Parity u v) : Within (bound u v) u v := by
  have he : ∀ a, (v ++ u).count a % 2 = 0 := by
    intro a
    have := h a
    rw [List.count_append]
    omega
  apply within_succ.mpr
  refine ⟨v ++ (v ++ u), ?_, _, ?_, clear_even v (v ++ u) he⟩
  · by_cases hv : v = []
    · left
      simp [hv]
    · exact Or.inr (Or.inr ⟨[],v,[],u,hv,by simp [List.append_assoc],by simp⟩)
  · simp [Nat.add_comm]

theorem connected_iff : (∃ n, Walk n u v) ↔ Parity u v := by
  refine ⟨fun ⟨_,h⟩ => walk_parity h, fun h => ?_⟩
  obtain ⟨k,_,hk⟩ := parity_within h
  exact ⟨k,hk⟩

/-- A finite check for the complement of connectivity, before equation search. -/
def compatible (u v : List α) :=
  (u ++ v).all (fun a => decide (u.count a % 2 = v.count a % 2))

theorem compatible_iff : compatible u v = true ↔ Parity u v := by
  simp only [compatible, List.all_eq_true, decide_eq_true_eq, List.mem_append]
  refine ⟨fun h a => ?_,fun h a _ => h a⟩
  by_cases ha : a ∈ u ∨ a ∈ v
  · exact h a ha
  · simp only [not_or] at ha
    simp [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]

/-- Output `none` represents infinite distance. -/
def distance (u v : List α) : Option ℕ :=
  if compatible u v then (List.range (bound u v + 1)).find? (test u v) else none

theorem distance_none : distance u v = none ↔ ¬ ∃ n, Walk n u v := by
  rw [connected_iff, distance]
  by_cases h : Parity u v
  · rw [if_pos (compatible_iff.mpr h), List.find?_eq_none]
    have hi := (test_iff u v _).mpr (parity_within h)
    exact ⟨fun hh => False.elim (hh _ (List.mem_range.mpr (Nat.lt_succ_self _)) hi),
      fun hh => False.elim (hh h)⟩
  · simp [compatible_iff, h]

theorem distance_min :
    distance u v = some k ↔ Walk k u v ∧ ∀ j, Walk j u v → k ≤ j := by
  rw [distance]
  by_cases h : Parity u v
  · rw [if_pos (compatible_iff.mpr h), List.find?_eq_some_iff_getElem]
    simp only [test_iff, List.length_range, List.getElem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨a,ha,hw⟩,i,_,rfl,hsmall⟩
      have hmin : ∀ j, Walk j u v → i ≤ j := by
        intro j hj
        by_contra! hc
        have h₁ := hsmall j hc
        have h₂ := (test_iff u v j).mpr ⟨j,le_rfl,hj⟩
        simp [h₂] at h₁
      have : a = i := Nat.le_antisymm ha (hmin a hw)
      subst a
      exact ⟨hw,hmin⟩
    · rintro ⟨hk,hmin⟩
      obtain ⟨a,ha,hw⟩ := parity_within h
      have := hmin a hw
      refine ⟨⟨k,le_rfl,hk⟩,k,by omega,rfl,?_⟩
      intro j hj
      cases hh : test u v j
      · rfl
      · obtain ⟨b,hb,hw⟩ := (test_iff u v j).mp hh
        have := hmin b hw
        omega
  · rw [if_neg (fun hh => h (compatible_iff.mp hh))]
    exact ⟨by simp,fun ht => False.elim (h (walk_parity ht.1))⟩

/-- A total exact algorithm for the gapped repeat on arbitrary words, with
    the two possible outputs specified using only genuine walks. -/
theorem conjecture_2_2_9 (u v : List α) :
    match distance u v with
    | none => ¬ ∃ n, Walk n u v
    | some k => Walk k u v ∧ ∀ j, Walk j u v → k ≤ j := by
  cases h : distance u v with
  | none => exact distance_none.mp h
  | some _ => exact distance_min.mp h

end MathResearch.Distance
