import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Quadratic equations with protected separators

We follow the Nielsen transformations reviewed in A. W. Lin and R. Majumdar,
*Quadratic word equations with length constraints, counter systems, and
Presburger arithmetic with divisibility*, LMCS 17(4), 2021, §3.1.

The extra separator lets one equation encode a system. Variables are
interpreted as words over the original alphabet, so they cannot absorb it.
-/

namespace MathResearch.Distance

inductive Token (α : Type) where
  | var (x : ℕ)
  | lit (a : α)
  | sep
  deriving DecidableEq

open Token

abbrev Term (α : Type) := List (Token α)
abbrev Equation (α : Type) := Term α × Term α
abbrev Env (α : Type) := ℕ → List α

variable {α : Type}

/-- The separator cannot be used in a substitution. -/
def denote (σ : Env α) : Token α → List (Option α)
  | var x => (σ x).map some
  | lit a => [some a]
  | sep => [none]

def raw (σ : Env α) : Token α → List α
  | var x => σ x
  | lit a => [a]
  | sep => []

theorem raw_map (σ : Env α) {t : Token α} (h : t ≠ sep) :
    (raw σ t).map some = denote σ t := by
  cases t <;> simp_all [raw, denote]

def eval (σ : Env α) (w : Term α) := w.flatMap (denote σ)

@[simp] theorem eval_nil (σ : Env α) : eval σ [] = [] := rfl

@[simp] theorem eval_cons (σ : Env α) (a : Token α) (w : Term α) :
    eval σ (a :: w) = denote σ a ++ eval σ w := by simp [eval]

@[simp] theorem eval_append (σ : Env α) (u v : Term α) :
    eval σ (u ++ v) = eval σ u ++ eval σ v := by simp [eval]

def Holds (e : Equation α) (σ : Env α) := eval σ e.1 = eval σ e.2

def Solvable (e : Equation α) := ∃ σ, Holds e σ

def size (e : Equation α) := e.1.length + e.2.length

def cost (e : Equation α) (σ : Env α) :=
  size e + (eval σ e.1).length + (eval σ e.2).length

@[simp] theorem holds_swap (e : Equation α) (σ : Env α) :
    Holds e.swap σ ↔ Holds e σ := by simp [Holds, eq_comm]

@[simp] theorem cost_swap (e : Equation α) (σ : Env α) :
    cost e.swap σ = cost e σ := by
  simp [cost, size]
  omega

variable [DecidableEq α]

def substWord (x : ℕ) (r w : Term α) :=
  w.flatMap (fun t => if t = var x then r else [t])

def substEq (x : ℕ) (r : Term α) (e : Equation α) : Equation α :=
  (substWord x r e.1, substWord x r e.2)

theorem eval_subst (x : ℕ) (r w : Term α) (σ τ : Env α)
    (hx : eval σ r = (τ x).map some) (hy : ∀ y, y ≠ x → σ y = τ y) :
    eval σ (substWord x r w) = eval τ w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [substWord, List.flatMap_cons] at ih ⊢
    rw [eval_append, ih, eval_cons]
    congr 1
    cases t with
    | var y =>
      by_cases eq : y = x
      · subst y
        simpa [denote] using hx
      · simp [eq, denote, hy y eq]
    | _ => simp [denote]

theorem subst_data (x : ℕ) (r : Term α) (e : Equation α) (σ τ : Env α)
    (hx : eval σ r = (τ x).map some) (hy : ∀ y, y ≠ x → σ y = τ y) :
    (Holds (substEq x r e) σ ↔ Holds e τ) ∧
    cost (substEq x r e) σ + size e = cost e τ + size (substEq x r e) := by
  simp only [cost, Holds, substEq, eval_subst x r _ σ τ hx hy]
  exact ⟨trivial, by omega⟩

def freq (t : Token α) (e : Equation α) := e.1.count t + e.2.count t

def Quadratic (e : Equation α) := ∀ x, freq (var x) e ≤ 2

/-- All token counts, including those of constants, are bounded by the input. -/
def Below (f e : Equation α) :=
  size f ≤ size e ∧ ∀ t, freq t f ≤ freq t e

theorem Below.refl (e : Equation α) : Below e e := ⟨le_rfl, fun _ => le_rfl⟩

theorem Below.trans {f e d : Equation α} (h : Below f e) (g : Below e d) : Below f d :=
  ⟨h.1.trans g.1, fun t => (h.2 t).trans (g.2 t)⟩

theorem Below.quadratic {f e : Equation α} (h : Below f e) (q : Quadratic e) :
    Quadratic f := fun x => (h.2 (var x)).trans (q x)

omit [DecidableEq α] in
@[simp] theorem size_swap (e : Equation α) : size e.swap = size e := by
  simp [size, Nat.add_comm]

@[simp] theorem freq_swap (t : Token α) (e : Equation α) : freq t e.swap = freq t e := by
  simp [freq, Nat.add_comm]

private theorem length_subst (x : ℕ) (r w : Term α) :
    (substWord x r w).length + w.count (var x) =
    w.length + w.count (var x) * r.length := by
  induction w with
  | nil => simp [substWord]
  | cons t w ih =>
    change (_ ++ substWord x r w).length + _ = _
    by_cases h : t = var x
    · subst t
      simp only [↓reduceIte, List.length_append, List.length_cons, List.count_cons_self,
        Nat.add_mul, Nat.one_mul]
      omega
    · simp only [if_neg h, List.length_append, List.length_cons, List.length_nil,
        List.count_cons_of_ne h]
      omega

private theorem count_subst (x : ℕ) (r w : Term α) (t : Token α) :
    (substWord x r w).count t + w.count (var x) * [var x].count t =
    w.count t + w.count (var x) * r.count t := by
  induction w with
  | nil => simp [substWord]
  | cons a w ih =>
    change (_ ++ substWord x r w).count t + _ = _
    by_cases h : a = var x
    · subst a
      simp only [↓reduceIte, List.count_append, List.count_cons_self,
        Nat.add_mul, Nat.one_mul]
      simp only [List.count_cons, List.count_nil, Nat.zero_add] at ih ⊢
      omega
    · simp only [if_neg h, List.count_append, List.count_cons_of_ne h]
      simp only [List.count_cons, List.count_nil] at ih ⊢
      omega

theorem size_subst (x : ℕ) (r : Term α) (e : Equation α) :
    size (substEq x r e) + freq (var x) e =
    size e + freq (var x) e * r.length := by
  simp only [size, freq, substEq, Nat.add_mul]
  have := length_subst x r e.1
  have := length_subst x r e.2
  omega

theorem freq_subst (x : ℕ) (r : Term α) (e : Equation α) (t : Token α) :
    freq t (substEq x r e) + freq (var x) e * [var x].count t =
    freq t e + freq (var x) e * r.count t := by
  simp only [freq, substEq, Nat.add_mul]
  have := count_subst x r e.1 t
  have := count_subst x r e.2 t
  omega

end MathResearch.Distance
