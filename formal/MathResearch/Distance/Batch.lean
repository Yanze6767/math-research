import MathResearch.Distance.Pattern

/-!
# Deleting an arbitrary scattered batch in the generated equivalence relation
-/

namespace MathResearch.Distance.Pattern

variable {α : Type} {a : α} {P : Family} {p : Shape} {x m n : ℕ}
  {u v w : List α}

/-- Remove n marked single letters, with no restriction on the gaps. -/
inductive Scatter (a : α) : ℕ → List α → List α → Prop where
  | done (w : List α) : Scatter a 0 w w
  | take (l : List α) {n : ℕ} {u v : List α} (h : Scatter a n u v) :
      Scatter a (n+1) (l ++ a :: u) (l ++ v)

theorem Scatter.pad (h : Scatter a n u v) (m : ℕ) :
    Scatter a (n+m) (List.replicate m a ++ u) v := by
  induction m with
  | zero => simpa
  | succ m ih =>
    simpa [List.replicate_succ, Nat.add_assoc] using Scatter.take [] ih

theorem Scatter.prefix (h : Scatter a n u v) (p : List α) :
    Scatter a n (p ++ u) (p ++ v) := by
  cases h with
  | done => exact .done _
  | take l h => simpa [List.append_assoc] using Scatter.take (p ++ l) h

theorem Scatter.extract [DecidableEq α] (h : n ≤ u.count a) : ∃ v, Scatter a n u v := by
  induction u generalizing n with
  | nil =>
    have : n = 0 := by simpa using h
    subst n
    exact ⟨_,.done _⟩
  | cons b u ih =>
    by_cases ha : b = a
    · subst b
      cases n with
      | zero => exact ⟨_,.done _⟩
      | succ n =>
        obtain ⟨v,hv⟩ := ih (n := n) (by simpa using h)
        exact ⟨v, Scatter.take [] hv⟩
    · obtain ⟨v,hv⟩ := ih (n := n) (by rwa [List.count_cons_of_ne ha] at h)
      exact ⟨b :: v, hv.prefix [b]⟩

theorem Scatter.count [DecidableEq α] (h : Scatter a n u v) (b : α) :
    u.count b = v.count b + if a = b then n else 0 := by
  induction h with
  | done => simp
  | take l h ih =>
    simp only [List.count_append, List.count_cons, beq_iff_eq]
    split_ifs at ih ⊢ <;> omega

theorem Scatter.length (h : Scatter a n u v) : u.length = v.length + n := by
  induction h with
  | done => simp
  | take l h ih =>
    simp only [List.length_append, List.length_cons]
    omega

def single (a : α) : ℕ → List α := fun _ => [a]
def doubleAt (a : α) (x : ℕ) : ℕ → List α :=
  fun y => if y = x then [a,a] else [a]

@[simp] theorem single_read (a : α) (s : Sign) : readBlock (single a) s = [a] := by
  simp [readBlock, single]

@[simp] theorem double_read (a : α) (x : ℕ) (s : Sign) :
    readBlock (doubleAt a x) s = if s.1 = x then [a,a] else [a] := by
  simp [readBlock, doubleAt]
  split_ifs <;> simp

/-- Map all variables to one letter. Double just the chosen variable in
    a second substitution. The two deletions have a common source. -/
theorem two_cuts (p : Shape) (x : ℕ) (h : Scatter a (mult p x) u v) :
    ∃ w, Cut (single a) p w u ∧ Cut (doubleAt a x) p w v := by
  induction p generalizing u v with
  | nil =>
    have hz : mult [] x = 0 := rfl
    rw [hz] at h
    cases h
    exact ⟨_,.done _,.done _⟩
  | cons s p ih =>
    by_cases hs : s.1 = x
    · have he : mult (s :: p) x = mult p x + 1 := by simp [mult, names, hs]
      rw [he] at h
      cases h with
      | take l h =>
        obtain ⟨w,h₁,h₂⟩ := ih h
        refine ⟨l ++ a :: a :: w, ?_, ?_⟩
        · simpa [List.append_assoc] using Cut.slot s l (h₁.surround [a] [])
        · simpa [List.append_assoc,hs] using Cut.slot s l h₂
    · have he : mult (s :: p) x = mult p x := by
        simp [mult, names, List.count_cons_of_ne hs]
      rw [he] at h
      obtain ⟨w,h₁,h₂⟩ := ih h
      exact ⟨a :: w, by simpa using Cut.slot s [] h₁, by simpa [hs] using Cut.slot s [] h₂⟩

theorem batch (gen : Generated P n) (h : Scatter a n u v) : Reach P u v := by
  induction gen generalizing u v with
  | @base p hp x =>
    by_cases hn : p = []
    · subst p
      have hz : mult [] x = 0 := rfl
      rw [hz] at h
      cases h
      exact .refl _
    obtain ⟨w,h₁,h₂⟩ := two_cuts p x h
    have hd : ∀ y, doubleAt a x y ≠ [] := by intro y; simp [doubleAt]; split <;> simp
    exact .trans (.symm (.step ⟨p,hp,hn,_,fun _ => by simp [single],h₁⟩))
      (.step ⟨p,hp,hn,_,hd,h₂⟩)
  | @sub m n _ _ hle ihm ihn =>
    have h₁ : Scatter a m (List.replicate n a ++ u) v := by
      simpa [Nat.sub_add_cancel hle] using h.pad n
    have h₂ : Scatter a n (List.replicate n a ++ u) u := by
      simpa using (Scatter.done (a := a) u).pad n
    exact .trans (.symm (ihn h₂)) (ihm h₁)

end MathResearch.Distance.Pattern
