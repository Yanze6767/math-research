import MathResearch.Distance.Equation

/-!
# Sound residual steps and bounds on the residual equation
-/

namespace MathResearch.Distance

open Token

variable {α : Type}

def front (a : Token α) (e : Equation α) : Equation α :=
  (a :: e.1, a :: e.2)

@[simp] theorem front_holds (a : Token α) (e : Equation α) (σ : Env α) :
    Holds (front a e) σ ↔ Holds e σ := by
  simp [front, Holds]

@[simp] theorem front_size (a : Token α) (e : Equation α) :
    size (front a e) = size e + 2 := by
  simp [size, front]
  omega

theorem front_cost (a : Token α) (e : Equation α) (σ : Env α) :
    cost (front a e) σ = cost e σ + 2 + 2 * (denote σ a).length := by
  unfold cost
  rw [front_size]
  simp [front]
  omega

variable [DecidableEq α]

theorem front_freq (a t : Token α) (e : Equation α) :
    freq t (front a e) = freq t e + 2 * [a].count t := by
  simp only [front, freq, List.count_cons, List.count_nil]
  omega

theorem front_below (a : Token α) (e : Equation α) : Below e (front a e) := by
  constructor
  · simp
  · intro t
    rw [front_freq]
    omega

def erase (x : ℕ) (e : Equation α) := substEq x [] e

def peel (x : ℕ) (a : Token α) (s t : Term α) : Equation α :=
  (var x :: substWord x [a, var x] s, substWord x [a, var x] t)

theorem peeled (x : ℕ) {a : Token α} (h : a ≠ var x) (s t : Term α) :
    substEq x [a, var x] (var x :: s, a :: t) = front a (peel x a s t) := by
  simp [front, peel, substEq, substWord, h]

theorem erase_size (x : ℕ) (e : Equation α) :
    size (erase x e) + freq (var x) e = size e := by
  simpa [erase] using size_subst x [] e

theorem erase_below (x : ℕ) (e : Equation α) : Below (erase x e) e := by
  constructor
  · have := erase_size x e
    omega
  · intro t
    have h := freq_subst x [] e t
    simp only [List.count_nil, Nat.mul_zero, Nat.add_zero] at h
    unfold erase
    omega

theorem peel_below (x : ℕ) {a : Token α} (h : a ≠ var x) (s t : Term α)
    (q : Quadratic (var x :: s, a :: t)) :
    Below (peel x a s t) (var x :: s, a :: t) := by
  specialize q x
  constructor
  · have h₁ := size_subst x [a, var x] (var x :: s, a :: t)
    rw [peeled x h, front_size] at h₁
    simp only [List.length_cons, List.length_nil] at h₁
    omega
  · intro b
    have h₁ := freq_subst x [a, var x] (var x :: s, a :: t) b
    rw [peeled x h, front_freq] at h₁
    have hf : [a, var x].count b = [var x].count b + [a].count b := by
      simp [List.count_cons]
    rw [hf, Nat.mul_add] at h₁
    have h₂ := Nat.mul_le_mul_right ([a].count b) q
    omega

def cancel : Equation α → List (Equation α)
  | (a :: s, b :: t) => if a = b then [(s, t)] else []
  | _ => []

def directed : Equation α → List (Equation α)
  | (var x :: s, t) =>
    erase x (var x :: s, t) :: match t with
    | a :: r => if a ≠ var x ∧ a ≠ sep then [peel x a s r] else []
    | [] => []
  | _ => []

/-- A single nondeterministic step. The last summand reverses the equation. -/
def next (e : Equation α) :=
  cancel e ++ directed e ++ (directed e.swap).map Prod.swap

theorem erase_sound (x : ℕ) (e : Equation α) (h : Solvable (erase x e)) : Solvable e := by
  obtain ⟨σ, hs⟩ := h
  let τ := Function.update σ x []
  refine ⟨τ, (subst_data x [] e σ τ ?_ ?_).1.mp hs⟩
  · simp [τ]
  · intro y hy
    simp [τ, hy]

theorem peel_sound (x : ℕ) {a : Token α} (h : a ≠ var x) (ha : a ≠ sep)
    (s t : Term α) (hs : Solvable (peel x a s t)) :
    Solvable (var x :: s, a :: t) := by
  obtain ⟨σ, hs⟩ := hs
  let τ := Function.update σ x (raw σ a ++ σ x)
  have hx : eval σ [a, var x] = (τ x).map some := by
    simp [τ, raw_map σ ha, denote]
  have hy : ∀ y, y ≠ x → σ y = τ y := by
    intro y hy
    simp [τ, hy]
  refine ⟨τ, (subst_data x _ _ σ τ hx hy).1.mp ?_⟩
  rw [peeled x h, front_holds]
  exact hs

def Safe (e f : Equation α) :=
  (Solvable f → Solvable e) ∧ (Quadratic e → Below f e)

theorem safe_swap (e f : Equation α) : Safe e.swap f.swap ↔ Safe e f := by
  simp [Safe, Solvable, Quadratic, Below]

theorem directed_safe {e f : Equation α} (hf : f ∈ directed e) : Safe e f := by
  rcases e with ⟨_ | ⟨x | _ | _, s⟩, t⟩ <;> try simp [directed] at hf
  rcases hf with rfl | hf
  · exact ⟨erase_sound _ _, fun _ => erase_below _ _⟩
  cases t with
  | nil => simp at hf
  | cons a t =>
    by_cases ha : a ≠ var x ∧ a ≠ sep
    · simp [ha] at hf
      subst f
      exact ⟨peel_sound x ha.1 ha.2 _ _, peel_below x ha.1 _ _⟩
    · simp [ha] at hf

theorem cancel_safe {e f : Equation α} (hf : f ∈ cancel e) : Safe e f := by
  rcases e with ⟨_ | ⟨a,s⟩, _ | ⟨b,t⟩⟩ <;> simp [cancel] at hf
  by_cases h : a = b
  · subst b
    simp at hf
    subst f
    exact ⟨fun ⟨σ, hs⟩ => ⟨σ, (front_holds a (s,t) σ).mpr hs⟩,
      fun _ => front_below a (s,t)⟩
  · simp [h] at hf

theorem next_safe {e f : Equation α} (hf : f ∈ next e) : Safe e f := by
  simp only [next, List.mem_append, List.mem_map] at hf
  rcases hf with (hf | hf) | ⟨g, hg, rfl⟩
  · exact cancel_safe hf
  · exact directed_safe hf
  · exact (safe_swap e g.swap).mp (by simpa using directed_safe hg)

end MathResearch.Distance
