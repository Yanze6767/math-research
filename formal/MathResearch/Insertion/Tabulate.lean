import MathResearch.Insertion.Index

/-!
# Verified tabulation by endpoint rank and interval length
-/

namespace MathResearch.Nesting.Word.Intervals

open Finset
abbrev Grid (α : Type) := α → α → ℕ

/-- Store a lookup function as data. This forces the arrays to be built
    before returning a table, so each read uses the existing arrays. -/
structure Memo (α : Type) where
  get : Grid α

abbrev Cache (α : Type) := Grid α → Memo α

@[noinline] def letterCache {n : ℕ} (f : Grid (Fin n)) : Memo (Fin n) :=
  let a := Array.ofFn (fun i => Array.ofFn (f i))
  ⟨fun i j =>
    let row := a[i.val]'(by simp [a])
    row[j.val]'(by simp [row, a])⟩

/-- Outside the valid endpoint rectangle use the defining function. -/
@[noinline] def intervalCache (n : ℕ) (f : Table) : Memo ℕ :=
  let a := Array.ofFn fun i : Fin (2*n+1) =>
    Array.ofFn fun j : Fin (2*n+1) => f i.val j.val
  ⟨fun i j =>
    if hi : i < 2*n+1 then
      let row := a[i]'(by simpa [a])
      if hj : j < 2*n+1 then row[j]'(by simpa [row,a]) else f i j
    else f i j⟩

@[simp] theorem letterCache_eq {n : ℕ} (f : Grid (Fin n)) : (letterCache f).get = f := by
  funext i j
  simp [letterCache]

@[simp] theorem intervalCache_eq (n : ℕ) (f : Table) : (intervalCache n f).get = f := by
  funext i j
  simp [intervalCache]

@[noinline] def update {α : Type} (cache : Cache α) (rank : Grid α)
    (step : Grid α → Grid α) (d : ℕ) (prev : Memo α) : Memo α :=
  cache (fun i j => if rank i j = d then step prev.get i j else prev.get i j)

/-- Each entry receives its final value once, on reaching its rank. -/
def fill {α : Type} (cache : Cache α) (rank : Grid α) (step : Grid α → Grid α) :
    ℕ → Memo α
  | 0 => ⟨fun _ _ => 0⟩
  | d+1 => update cache rank step d (fill cache rank step d)

theorem fill_eq {α : Type} {rank target : Grid α} {cache : Cache α}
    {step : Grid α → Grid α} (cache_ok : ∀ f, (cache f).get = f)
    (step_ok : ∀ i j f, (∀ a b, rank a b < rank i j → f a b = target a b) →
       step f i j = target i j)
    {d : ℕ} {i j : α} (hd : rank i j < d) :
    (fill cache rank step d).get i j = target i j := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    rw [fill,update,cache_ok]
    split
    · rename_i he
      exact step_ok _ _ _ fun a b hl => ih (by omega)
    · exact ih (by omega)

theorem Best.unique {P : ℕ → Prop} {v u : ℕ} (h : Best P v) (k : Best P u) : v = u := by
  apply Nat.le_antisymm
  · exact h.ok.elim (fun e => e.symm ▸ Nat.zero_le u) (k.bound v)
  · exact k.ok.elim (fun e => e.symm ▸ Nat.zero_le v) (h.bound u)

end MathResearch.Nesting.Word.Intervals
