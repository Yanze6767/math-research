import MathResearch.Distance.Equation

/-!
# Nabergall's gapped repeat move on arbitrary finite words
-/

namespace MathResearch.Distance

variable {α : Type} {u v w : List α} {m n : ℕ}

/-- Exactly one deletion, with both copies contiguous and the gap arbitrary.
    The repeated block is required to be nonempty. -/
def Delete (u v : List α) : Prop :=
  ∃ l x b r : List α, x ≠ [] ∧
    u = l ++ x ++ b ++ x ++ r ∧ v = l ++ b ++ r

def Adj (u v : List α) := Delete u v ∨ Delete v u

/-- A genuine walk, with no identity padding. -/
inductive Walk : ℕ → List α → List α → Prop where
  | nil (u : List α) : Walk 0 u u
  | step {u w v : List α} {n : ℕ} (first : Adj u w) (rest : Walk n w v) :
      Walk (n+1) u v

def Within (n : ℕ) (u v : List α) : Prop := ∃ k ≤ n, Walk k u v

@[simp] theorem within_zero : Within 0 u v ↔ u = v := by
  constructor
  · rintro ⟨k,hk,h⟩
    have hk' : k = 0 := by omega
    subst k
    cases h
    rfl
  · rintro rfl
    exact ⟨0,le_rfl,.nil _⟩

theorem within_succ :
    Within (n+1) u v ↔ ∃ w, (u = w ∨ Adj u w) ∧ Within n w v := by
  constructor
  · rintro ⟨k,hk,h⟩
    cases h with
    | nil => exact ⟨_, Or.inl rfl, 0, Nat.zero_le _, .nil _⟩
    | step ha hw => exact ⟨_, Or.inr ha, _, Nat.le_of_succ_le_succ hk, hw⟩
  · rintro ⟨w, rfl | ha, k, hk, hw⟩
    · exact ⟨k, Nat.le_succ_of_le hk, hw⟩
    · exact ⟨k+1, Nat.succ_le_succ hk, .step ha hw⟩

/-- True selects the longer side, false the shorter. -/
def side (d : Bool) (l x b r : List α) :=
  if d then l ++ x ++ b ++ x ++ r else l ++ b ++ r

theorem step_iff :
    u = w ∨ Adj u w ↔
    ∃ (d : Bool) (l x b r : List α), u = side d l x b r ∧ w = side (!d) l x b r := by
  constructor
  · rintro (rfl | ⟨l,x,b,r,_,hl,hr⟩ | ⟨l,x,b,r,_,hl,hr⟩)
    · exact ⟨false, [], [], [], _, rfl, rfl⟩
    · exact ⟨true,l,x,b,r,hl,hr⟩
    · exact ⟨false,l,x,b,r,hr,hl⟩
  · rintro ⟨d,l,x,b,r,rfl,rfl⟩
    by_cases hx : x = []
    · left
      simp [hx, side]
    · right
      cases d
      · exact Or.inr ⟨l,x,b,r,hx,rfl,rfl⟩
      · exact Or.inl ⟨l,x,b,r,hx,rfl,rfl⟩

def value (σ : Env α) (i : ℕ) (d : Bool) :=
  side d (σ (4*i)) (σ (4*i+1)) (σ (4*i+2)) (σ (4*i+3))

/-- The head move uses the highest four variable numbers, leaving lower
    variable numbers free to describe the remaining moves. -/
def Fits (σ : Env α) (v : List α) : List Bool → List α → Prop
  | [], u => u = v
  | d :: ds, u =>
    u = value σ ds.length d ∧ Fits σ v ds (value σ ds.length (!d))

theorem fits_congr {σ τ : Env α} {ds : List Bool}
    (h : ∀ j, j < 4 * ds.length → σ j = τ j) : Fits σ v ds u ↔ Fits τ v ds u := by
  induction ds generalizing u with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons] at h
    have he : ∀ b, value σ ds.length b = value τ ds.length b := by
      intro b
      unfold value
      rw [h _ (by omega), h (4*ds.length+1) (by omega), h (4*ds.length+2) (by omega),
        h (4*ds.length+3) (by omega)]
    rw [Fits, Fits, he, he, ih (fun j hj => h j (by omega))]

def extend (σ : Env α) (i : ℕ) (l x b r : List α) : Env α :=
  fun j => if j = 4*i then l else if j = 4*i+1 then x else if j = 4*i+2 then b
    else if j = 4*i+3 then r else σ j

@[simp] theorem extend_value (σ : Env α) (i : ℕ) (d : Bool) (l x b r : List α) :
    value (extend σ i l x b r) i d = side d l x b r := by
  simp [value, extend]

theorem fits_within {σ : Env α} {ds : List Bool} (h : Fits σ v ds u) :
    Within ds.length u v := by
  induction ds generalizing u with
  | nil => exact within_zero.mpr h
  | cons d ds ih =>
    rw [Fits] at h
    rw [List.length_cons, within_succ]
    exact ⟨_,step_iff.mpr ⟨d,_,_,_,_,h.1,rfl⟩, ih h.2⟩

theorem within_fits (h : Within n u v) :
    ∃ ds : List Bool, ds.length = n ∧ ∃ σ, Fits σ v ds u := by
  induction n generalizing u with
  | zero => exact ⟨[],rfl,fun _ => [],within_zero.mp h⟩
  | succ n ih =>
    obtain ⟨w,hw,hr⟩ := within_succ.mp h
    obtain ⟨d,l,x,b,r,hl,he⟩ := step_iff.mp hw
    obtain ⟨ds,hn,σ,hs⟩ := ih hr
    let τ := extend σ ds.length l x b r
    have ht : Fits τ v ds w := by
      apply (fits_congr (σ := σ) _).mp hs
      intro j hj
      unfold τ extend
      split_ifs <;> first | omega | rfl
    refine ⟨d :: ds, by simp [hn], τ, ?_⟩
    rw [Fits]
    simp only [τ, extend_value, hl, ← he]
    exact ⟨trivial,ht⟩

end MathResearch.Distance
