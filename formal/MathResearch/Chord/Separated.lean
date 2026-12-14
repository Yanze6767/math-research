import MathResearch.Chord.Inside

/-!
# The separated-triple obstruction

This is the obstruction of Burns, Jonoska and Saito, Lemma 4.4. Start
with the separator and its two witnesses on the inner side, the rest
on the outer side. Change one endpoint of each witness in turn.
-/

namespace MathResearch.Chord.Diagram

variable {n : ℕ} {w : Diagram n} {z i o : Fin n}

/-- The two Boolean arguments control the exterior and interior witnesses. -/
def plan (z i o : Fin n) (a b : Bool) : Choice n := fun j s =>
  if j = z then false else if j = i then s && b else if j = o then s && a else true

private theorem apart (inside : w.Contains z i) (outside : w.Outside z o) :
    z ≠ i ∧ z ≠ o ∧ i ≠ o ∧ w.Outside i z ∧ w.Outside i o := by
  have iz := w.ordered z
  have ii := w.ordered i
  have io := w.ordered o
  unfold Outside Nesting.Word.Contains at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · omega
  · omega

theorem separator_free (inside : w.Contains z i) (outside : w.Outside z o) (a : Bool) :
    Isolated (w.mat (plan z i o a false)) (some z) := by
  obtain ⟨zi, _, _, _, _⟩ := apart inside outside
  have f : ∀ t, plan z i o a false z t = false := by simp [plan]
  apply isolated_of_row
  rintro (_ | j)
  · rw [w.symmetry, w.base, f, f, if_pos rfl]
  by_cases e : z = j
  · subst j; exact w.diag _ _
  by_cases u : j = i
  · subst j
    rw [inner_contains (f _) (f _) (by simp [plan, Ne.symm zi]) inside]
    simp [plan, Ne.symm zi]
  by_cases v : j = o
  · subst j; exact inner_misses (f _) (f _) outside
  exact inner_outer e (f _) (f _) (by simp [plan, Ne.symm e, u, v])
    (by simp [plan, Ne.symm e, u, v])

theorem inside_free (inside : w.Contains z i) (outside : w.Outside z o) (a : Bool) :
    Isolated (w.mat (plan z i o a false)) (some i) := by
  obtain ⟨zi, _, _, iz, io⟩ := apart inside outside
  have f : ∀ t, plan z i o a false i t = false := by simp [plan, Ne.symm zi]
  apply isolated_of_row
  rintro (_ | j)
  · rw [w.symmetry, w.base, f, f, if_pos rfl]
  by_cases e : i = j
  · subst j; exact w.diag _ _
  by_cases u : j = z
  · subst j; exact inner_misses (f _) (f _) iz
  by_cases v : j = o
  · subst j; exact inner_misses (f _) (f _) io
  exact inner_outer e (f _) (f _) (by simp [plan, u, Ne.symm e, v])
    (by simp [plan, u, Ne.symm e, v])

theorem outside_free (inside : w.Contains z i) (outside : w.Outside z o) :
    Isolated (w.mat (plan z i o false false)) (some o) := by
  obtain ⟨_, zo, io, _, _⟩ := apart inside outside
  have f : ∀ t, plan z i o false false o t = false := by
    simp [plan, Ne.symm zo, Ne.symm io]
  apply isolated_of_row
  rintro (_ | j)
  · rw [w.symmetry, w.base, f, f, if_pos rfl]
  by_cases e : o = j
  · subst j; exact w.diag _ _
  by_cases u : j = z
  · subst j; exact (separator_free inside outside false (some o)).1
  by_cases v : j = i
  · subst j; exact (inside_free inside outside false (some o)).1
  exact inner_outer e (f _) (f _) (by simp [plan, u, v, Ne.symm e])
    (by simp [plan, u, v, Ne.symm e])

theorem base_free (w : Diagram n) (z i o : Fin n) :
    Isolated (w.mat (plan z i o false false)) none := by
  apply isolated_of_row
  rintro (_ | j)
  · exact w.diag _ _
  · simp [w.base, plan]

theorem rise_one (inside : w.Contains z i) (outside : w.Outside z o) :
    w.genus (plan z i o true false) = w.genus (plan z i o false false) + 1 := by
  obtain ⟨_, zo, io, _, _⟩ := apart inside outside
  have move : Away (w.mat (plan z i o false false)) (w.mat (plan z i o true false)) (some o) := by
    apply w.away
    intro j h
    funext s
    simp [plan, h]
  have link : w.mat (plan z i o true false) none (some o) = 1 := by
    simp [w.base, plan, Ne.symm zo, Ne.symm io]
  rw [w.genus_eq, w.genus_eq]
  exact move.rise (outside_free inside outside) (w.base_free z i o) (by simp)
    ((w.symmetry _ _ _).trans link) link

theorem rise_two (inside : w.Contains z i) (outside : w.Outside z o) :
    w.genus (plan z i o true true) = w.genus (plan z i o true false) + 1 := by
  obtain ⟨zi, _, _, _, _⟩ := apart inside outside
  have move : Away (w.mat (plan z i o true false)) (w.mat (plan z i o true true)) (some i) := by
    apply w.away
    intro j h
    funext s
    simp [plan, h]
  have link : w.mat (plan z i o true true) (some z) (some i) = 1 := by
    rw [inner_contains (by simp [plan]) (by simp [plan]) (by simp [plan, Ne.symm zi]) inside]
    simp [plan, Ne.symm zi]
  rw [w.genus_eq, w.genus_eq]
  exact move.rise (inside_free inside outside true) (separator_free inside outside true)
    (by simpa using zi) ((w.symmetry _ _ _).trans link) link

theorem three_of_separated (h : w.Separated) :
    ∃ g, w.Attains g ∧ w.Attains (g+1) ∧ w.Attains (g+2) := by
  obtain ⟨z,i,o,hi,ho⟩ := h
  refine ⟨_, ⟨plan z i o false false, rfl⟩,
    ⟨plan z i o true false, rise_one hi ho⟩, ⟨plan z i o true true, ?_⟩⟩
  rw [rise_two hi ho, rise_one hi ho]

end MathResearch.Chord.Diagram
