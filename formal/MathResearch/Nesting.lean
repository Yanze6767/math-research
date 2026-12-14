import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt

/-!
# Nesting index of a double occurrence word

R. C. Arredondo, *Properties of Graphs Used to Model DNA Recombination*,
University of South Florida, 2014, §3.3 and Conjecture 1 on p. 42.
The alphabet is fixed, with one label per pair of positions. A restriction
retains the original position numbers and changes the set of live letters.
-/

namespace MathResearch.Nesting

open Finset

/-- The two occurrences of each letter occupy distinct positions in `[0, 2n)`. -/
structure Word (n : ℕ) where
  l : Fin n → ℕ
  r : Fin n → ℕ
  ordered : ∀ i, l i < r i
  bounded : ∀ i, r i < 2 * n
  left_unique : ∀ i j, l i = l j → i = j
  right_unique : ∀ i j, r i = r j → i = j
  separate : ∀ i j, l i ≠ r j

variable {n : ℕ}

namespace Word

variable (w : Word n)

/-- Some endpoint of `y` lies strictly between the two copies of `x`. -/
def Hits (x y : Fin n) : Prop :=
  (w.l x < w.l y ∧ w.l y < w.r x) ∨ (w.l x < w.r y ∧ w.r y < w.r x)

def Cross (x y : Fin n) : Prop := w.Hits x y ∧ w.Hits y x

def Contains (x y : Fin n) : Prop := w.l x < w.l y ∧ w.r y < w.r x

instance (x y : Fin n) : Decidable (w.Hits x y) := by unfold Hits; infer_instance
instance (x y : Fin n) : Decidable (w.Cross x y) := by unfold Cross; infer_instance
instance (x y : Fin n) : Decidable (w.Contains x y) := by unfold Contains; infer_instance

theorem hits_ne {x y : Fin n} (h : w.Hits x y) : x ≠ y := by
  rintro rfl
  simp [Hits] at h

theorem contains_not_cross {x y : Fin n} (h : w.Contains x y) : ¬w.Cross x y := by
  rintro ⟨_, hy⟩
  unfold Contains at h
  unfold Hits at hy
  omega

theorem hits_not_contained {x y : Fin n} (h : w.Hits x y) : ¬w.Contains y x := by
  unfold Hits at h
  unfold Contains
  omega

/-- Pairwise alternation gives a repeat. Pairwise nesting gives a return.
In both cases all first occurrences precede all second occurrences. -/
def Uniform (U : Finset (Fin n)) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → w.Cross x y) ∨
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → w.Contains x y ∨ w.Contains y x)

/-- A contiguous repeat or return in the restriction to `S`. The intervals
of a uniform family intersect pairwise, so their union fills its span.
The last condition excludes every live foreign endpoint in that span. -/
def Block (S U : Finset (Fin n)) : Prop :=
  U.Nonempty ∧ U ⊆ S ∧ w.Uniform U ∧
    ∀ x ∈ U, ∀ y ∈ S, w.Hits x y → y ∈ U

/-- All blocks have the same union as the maximal blocks, since the
underlying word is finite. A round removes that union simultaneously. -/
def Round (S R : Finset (Fin n)) : Prop :=
  ∀ x, x ∈ R ↔ ∃ U, w.Block S U ∧ x ∈ U

/-- Existence of a reduction to the empty word in exactly the specified
number of steps. An unproductive round does not affect the minimum. -/
inductive Reduces : Finset (Fin n) → ℕ → Prop
  | empty : Reduces ∅ 0
  | single {S : Finset (Fin n)} {k x} (hx : x ∈ S) (next : Reduces (S.erase x) k) :
      Reduces S (k + 1)
  | round {S R k} (hr : w.Round S R) (next : Reduces (S \ R) k) : Reduces S (k + 1)

def HasIndex (k : ℕ) : Prop :=
  w.Reduces univ k ∧ ∀ j, w.Reduces univ j → k ≤ j

/-- Isolate any restriction by single deletions and then reduce it. -/
theorem pad {S U : Finset (Fin n)} {k : ℕ} (hu : w.Reduces U k) (hs : U ⊆ S) :
    w.Reduces S (S.card - U.card + k) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : U = S
    · subst S
      simpa using hu
    · obtain ⟨x, hx, hn⟩ := Finset.exists_of_ssubset (show U ⊂ S from
        ⟨hs, fun h => e (Finset.Subset.antisymm hs h)⟩)
      have small : U ⊆ S.erase x := by
        intro y hy
        exact mem_erase.mpr ⟨by rintro rfl; exact hn hy, hs hy⟩
      have size := Finset.card_le_card small
      have z := Reduces.single hx (ih _ (Finset.erase_ssubset hx) small)
      rw [Finset.card_erase_of_mem hx] at size z
      have : 0 < S.card := card_pos.mpr ⟨x, hx⟩
      convert z using 1
      omega

theorem Round.reduces {w : Word n} {U : Finset (Fin n)} (hr : w.Round U U) :
    w.Reduces U 1 :=
  Reduces.round hr (by simpa using (Reduces.empty (w := w)) : w.Reduces (U \ U) 0)

theorem Block.round {w : Word n} {U : Finset (Fin n)} (hu : w.Block U U) :
    w.Round U U := by
  intro x
  constructor
  · exact fun hx => ⟨U, hu, hx⟩
  · rintro ⟨V, hV, hx⟩
    exact hV.2.1 hx

/-- A final block can be isolated by single deletions. -/
theorem finish {S U : Finset (Fin n)} (hu : w.Block U U) (hs : U ⊆ S) :
    w.Reduces S (S.card - U.card + 1) :=
  w.pad hu.round.reduces hs

end Word

/-- Size counts distinct letters. The manuscript's length is twice the size. -/
def IsMinimum (k m : ℕ) : Prop :=
  (∃ w : Word m, w.HasIndex k) ∧ ∀ s : ℕ, (∃ w : Word s, w.HasIndex k) → m ≤ s

def Conjecture1 : Prop := ∀ k : ℕ, 0 < k → IsMinimum k (k + Nat.sqrt (k - 1))

end MathResearch.Nesting
