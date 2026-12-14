import MathResearch.Distance.Moves
import MathResearch.Distance.Search

/-!
# Encoding all the steps of one path as one quadratic equation
-/

namespace MathResearch.Distance

open Token

variable {α : Type} {u v : List α}

def cells (i : ℕ) (d : Bool) : Term α :=
  side d [var (4*i)] [var (4*i+1)] [var (4*i+2)] [var (4*i+3)]

@[simp] theorem eval_cells (σ : Env α) (i : ℕ) (d : Bool) :
    eval σ (cells i d) = (value σ i d).map some := by
  cases d <;> simp [cells, side, value, denote, List.append_assoc]

@[simp] theorem eval_lit (σ : Env α) (u : List α) :
    eval σ (u.map lit) = u.map some := by
  induction u <;> simp_all [denote]

/-- A protected marker forces simultaneous matching of all interfaces. -/
theorem sep_eq (u v : List α) (s t : List (Option α)) :
    u.map some ++ none :: s = v.map some ++ none :: t ↔ u = v ∧ s = t := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a u ih => cases v <;> simp [ih, and_assoc]

def pack (v : List α) : List Bool → Term α → Equation α
  | [], w => (w, v.map lit)
  | d :: ds, w =>
    let e := pack v ds (cells ds.length (!d))
    (w ++ sep :: e.1, cells ds.length d ++ sep :: e.2)

theorem pack_holds (w : Term α) (ds : List Bool) (σ : Env α)
    (hw : eval σ w = u.map some) :
    Holds (pack v ds w) σ ↔ Fits σ v ds u := by
  induction ds generalizing u w with
  | nil =>
    simp only [Holds, pack, hw, eval_lit, Fits]
    exact (List.map_injective_iff.mpr (fun _ _ h => Option.some.inj h)).eq_iff
  | cons d ds ih =>
    rw [Fits, ← ih _ (eval_cells σ _ _)]
    simp only [Holds, pack, eval_append, hw, eval_cons, eval_cells, denote,
      List.cons_append, List.nil_append, sep_eq]

def encode (u v : List α) (ds : List Bool) := pack v ds (u.map lit)

theorem encode_iff (ds : List Bool) : Solvable (encode u v ds) ↔ ∃ σ, Fits σ v ds u := by
  unfold Solvable encode
  exact exists_congr (fun σ => pack_holds _ _ _ (eval_lit σ u))

variable [DecidableEq α]

@[simp] theorem count_lit (x : ℕ) (v : List α) :
    (v.map lit).count (var x) = 0 := by
  simp [List.count_eq_zero]

private theorem count_cells (d : Bool) (i x : ℕ) :
    (cells (α := α) i d).count (var x) + (cells (α := α) i (!d)).count (var x) =
    if 4*i ≤ x ∧ x < 4*(i+1) then 2 else 0 := by
  cases d <;> simp [cells, side, List.count_cons, beq_iff_eq] <;> split_ifs <;> omega

theorem freq_pack (v : List α) (ds : List Bool) (w : Term α) (x : ℕ) :
    freq (var x) (pack v ds w) = w.count (var x) + if x < 4 * ds.length then 2 else 0 := by
  induction ds generalizing w with
  | nil => simp [freq, pack]
  | cons d ds ih =>
    specialize ih (cells ds.length (!d))
    have hc := count_cells (α := α) d ds.length x
    simp only [freq, pack, List.count_append, List.count_cons_of_ne (show sep ≠ var x by simp),
      List.length_cons] at ih ⊢
    split_ifs at ih hc ⊢ <;> omega

theorem encode_quadratic (u v : List α) (ds : List Bool) : Quadratic (encode u v ds) := by
  intro x
  rw [encode, freq_pack, count_lit]
  split <;> decide

def orientations : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (orientations k).map (true :: ·) ++ (orientations k).map (false :: ·)

theorem orientations_iff (ds : List Bool) (k : ℕ) : ds ∈ orientations k ↔ ds.length = k := by
  induction k generalizing ds with
  | zero => simp [orientations]
  | succ k ih =>
    rcases ds with _ | ⟨_ | _, ds⟩ <;> simp [orientations, ih]

def test (u v : List α) (k : ℕ) :=
  (orientations k).any (fun ds => decideEqn (encode u v ds))

/-- No assumptions on the lengths or alphabets of intermediate words. -/
theorem test_iff (u v : List α) (k : ℕ) :
    test u v k = true ↔ Within k u v := by
  simp only [test, List.any_eq_true, orientations_iff, decideEqn_iff (encode_quadratic _ _ _),
    encode_iff]
  refine ⟨?_, within_fits⟩
  rintro ⟨ds, rfl, σ, h⟩
  exact fits_within h

end MathResearch.Distance
