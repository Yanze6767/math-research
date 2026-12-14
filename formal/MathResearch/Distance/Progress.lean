import MathResearch.Distance.Rules

/-!
# Every solution of a nonempty quadratic equation admits a decreasing step
-/

namespace MathResearch.Distance

open Token

variable {α : Type} [DecidableEq α]

def Advance (e : Equation α) (σ : Env α) :=
  ∃ f ∈ next e, ∃ τ, Holds f τ ∧ cost f τ < cost e σ

theorem advance_symm {e : Equation α} {σ : Env α} (h : Advance e.swap σ) :
    Advance e σ := by
  obtain ⟨f, hf, τ, ht, hc⟩ := h
  refine ⟨f.swap, ?_, τ, (holds_swap _ _).mpr ht, by simpa using hc⟩
  simp only [next, List.mem_append, List.mem_map] at hf ⊢
  rcases hf with (hf | hf) | ⟨g,hg,rfl⟩
  · left
    left
    rcases e with ⟨_ | ⟨a,s⟩, _ | ⟨b,t⟩⟩ <;> simp [cancel] at hf
    by_cases hab : b = a
    · subst b
      simp at hf
      simp [cancel, hf]
    · simp [hab] at hf
  · exact Or.inr ⟨f,hf,rfl⟩
  · exact Or.inl (Or.inr (by simpa using hg))

theorem advance_cancel (a : Token α) (s t : Term α) (σ : Env α)
    (h : Holds (front a (s,t)) σ) : Advance (front a (s,t)) σ := by
  refine ⟨(s,t), by simp [next, cancel, front], σ, (front_holds _ _ _).mp h, ?_⟩
  rw [front_cost]
  omega

theorem advance_erase (x : ℕ) (s t : Term α) (σ : Env α)
    (h : Holds (var x :: s, t) σ) (hz : σ x = []) :
    Advance (var x :: s, t) σ := by
  let e : Equation α := (var x :: s, t)
  have he := subst_data x [] e σ σ (by simp [hz]) (fun _ _ => rfl)
  refine ⟨erase x e, by simp [e, next, directed], σ, he.1.mpr h, ?_⟩
  have hp : 0 < freq (var x) e := by simp [e, freq]; omega
  have hl := erase_size x e
  change cost (erase x e) σ < cost e σ
  have hc := he.2
  unfold erase at *
  omega

omit [DecidableEq α] in
private theorem literal_tail {a : Token α} {u : List α} {σ : Env α}
    (h : ∃ w, u.map some = denote σ a ++ w) :
    a ≠ sep ∧ ∃ r, u = raw σ a ++ r := by
  obtain ⟨w, hw⟩ := h
  have ha : a ≠ sep := by
    rintro rfl
    cases u <;> simp [denote] at hw
  refine ⟨ha, w.filterMap id, ?_⟩
  rw [← raw_map σ ha] at hw
  simpa using congrArg (List.filterMap id) hw

theorem advance_peel (x : ℕ) {a : Token α} (hne : a ≠ var x)
    (s t : Term α) (σ : Env α)
    (q : Quadratic (var x :: s, a :: t))
    (h : Holds (var x :: s, a :: t) σ) (ha : denote σ a ≠ [])
    (hp : ∃ w, (σ x).map some = denote σ a ++ w) :
    Advance (var x :: s, a :: t) σ := by
  obtain ⟨hs, r, hr⟩ := literal_tail hp
  let τ := Function.update σ x r
  have he : denote τ a = denote σ a := by
    cases a with
    | var y =>
      have hy : y ≠ x := by simpa using hne
      simp [denote, τ, hy]
    | _ => rfl
  have hx : eval τ [a, var x] = (σ x).map some := by
    simp only [eval_cons, eval_nil, List.append_nil, he]
    rw [hr, List.map_append, raw_map σ hs]
    simp [denote, τ]
  have hy : ∀ y, y ≠ x → τ y = σ y := by
    intro y hy
    simp [τ, hy]
  have hd := subst_data x _ (var x :: s, a :: t) τ σ hx hy
  rw [peeled x hne, front_holds, front_cost, front_size, he] at hd
  refine ⟨peel x a s t, by simp [next, directed, hne, hs], τ, hd.1.mpr h, ?_⟩
  have hq := (peel_below x hne s t q).1
  have hl : 0 < (denote σ a).length := List.length_pos_iff.mpr ha
  have hc := hd.2
  omega

private theorem zero_head (a : Token α) (s t : Term α) (σ : Env α)
    (h : Holds (a :: s, t) σ) (ha : denote σ a = []) :
    Advance (a :: s, t) σ := by
  cases a with
  | var x => exact advance_erase x s t σ h (by simpa [denote] using ha)
  | _ => simp [denote] at ha

@[simp] theorem quadratic_swap (e : Equation α) : Quadratic e.swap ↔ Quadratic e := by
  simp [Quadratic]

private theorem prefix_case {a b : Token α} {s t : Term α} {σ : Env α}
    (q : Quadratic (a :: s, b :: t)) (h : Holds (a :: s, b :: t) σ)
    (hne : a ≠ b) (hb : denote σ b ≠ [])
    (hp : ∃ w, denote σ a = denote σ b ++ w) : Advance (a :: s, b :: t) σ := by
  by_cases hv : ∃ x, a = var x
  · obtain ⟨x,rfl⟩ := hv
    exact advance_peel x (Ne.symm hne) s t σ q h hb hp
  have hl : (denote σ a).length = 1 := by cases a <;> simp_all [denote]
  obtain ⟨w, hw⟩ := hp
  have hz : w = [] := by
    rw [hw, List.length_append] at hl
    have := List.length_pos_iff.mpr hb
    exact List.length_eq_zero_iff.mp (by omega)
  simp only [hz, List.append_nil] at hw
  have bv : ∃ x, b = var x := by
    cases a <;> cases b <;> simp_all [denote]
  obtain ⟨y,rfl⟩ := bv
  apply advance_symm
  exact advance_peel y hne t s σ ((quadratic_swap _).mpr q)
    ((holds_swap _ _).mpr h) (by rw [hw]; exact hb) ⟨[], by simpa using hw.symm⟩

/-- A solution determines at least one successful branch. -/
theorem progress {e : Equation α} {σ : Env α} (q : Quadratic e)
    (h : Holds e σ) (hne : e ≠ ([], [])) : Advance e σ := by
  rcases e with ⟨_ | ⟨a,s⟩, _ | ⟨b,t⟩⟩
  · exact False.elim (hne rfl)
  · apply advance_symm
    exact zero_head b t [] σ ((holds_swap _ _).mpr h) (by simp [Holds] at h; tauto)
  · exact zero_head a s [] σ h (by simp [Holds] at h; tauto)
  · by_cases hab : a = b
    · subst b
      exact advance_cancel a s t σ h
    by_cases ha : denote σ a = []
    · exact zero_head a s (b :: t) σ h ha
    by_cases hb : denote σ b = []
    · apply advance_symm
      exact zero_head b t (a :: s) σ ((holds_swap _ _).mpr h) hb
    have h' := h
    simp only [Holds, eval_cons, List.append_eq_append_iff] at h'
    rcases h' with ⟨w,hw,_⟩ | ⟨w,hw,_⟩
    · apply advance_symm
      exact prefix_case ((quadratic_swap _).mpr q) ((holds_swap _ _).mpr h)
        (Ne.symm hab) ha ⟨w,hw⟩
    · exact prefix_case q h hab hb ⟨w,hw⟩

end MathResearch.Distance
