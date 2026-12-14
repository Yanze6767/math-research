import MathResearch.Chord.Tests

/-!
# Structural tests for the two standard families

A chord is adjacent if one of the two open arcs between its feet is
empty. In a linear representative either its two feet are successive,
or they enclose all other feet. The second family has a triangle of
pairwise crossings, adjacent pairs elsewhere and no separated triple.
-/

namespace MathResearch.Chord

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Mat ι}

/-- A two-vector formula with exceptional rows. Record the two sums and
one unconstrained output bit per exceptional row. -/
theorem rows_upper (u v : ι → Bit) (E : Finset ι)
    (shape : ∀ i, i ∉ E → ∀ j, M i j = u i * v j + v i * u j) :
    (outputs M).card ≤ 4 * 2 ^ E.card := by
  let F : (Bit × Bit) × (↥E → Bit) → (ι → Bit) := fun c i =>
    if h : i ∈ E then c.2 ⟨i,h⟩ else u i * c.1.1 + v i * c.1.2
  have sub : outputs M ⊆ univ.image F := by
    intro f hf
    obtain ⟨t, rfl⟩ := mem_outputs.mp hf
    refine mem_image.mpr ⟨((∑ j, v j * t j, ∑ j, u j * t j), fun i => eval M t i.val),
      mem_univ _, ?_⟩
    funext i
    by_cases e : i ∈ E
    · simp [F, e]
    · simp only [F, dif_neg e, eval, shape i e, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  have small := (card_le_card sub).trans card_image_le
  simpa [Fintype.card_prod, Fintype.card_fun, Bit, ZMod.card] using small

namespace Diagram

variable {n : ℕ} {w : Diagram n} {x y z i j : Fin n}

def Adjacent (w : Diagram n) (i : Fin n) : Prop :=
  (∀ j, ¬ w.Hits i j) ∨ (∀ j, i ≠ j → w.Contains i j)

def Paired (w : Diagram n) : Prop := ∀ i, w.Adjacent i

def Triangle (w : Diagram n) (x y z : Fin n) : Prop :=
  w.Cross x y ∧ w.Cross x z ∧ w.Cross y z

def Triangular (w : Diagram n) : Prop :=
  ¬ w.Separated ∧ ∃ x y z, w.Triangle x y z ∧
    ∀ i, i ≠ x → i ≠ y → i ≠ z → w.Adjacent i

theorem Adjacent.isolated (h : w.Adjacent i) (j : Fin n) : ¬w.Cross i j := by
  intro c
  rcases h with a | a
  · exact a j c.1
  · exact w.contains_not_cross (a j (crossed_ne c)) c

theorem Paired.simple (h : w.Paired) : ¬w.Separated := by
  rintro ⟨i,j,k, inside, out⟩
  rcases h i with a | a
  · exact a j (Or.inl ⟨inside.1, lt_trans (w.ordered j) inside.2⟩)
  have li := w.ordered i
  have lk := w.ordered k
  unfold Outside Nesting.Word.Contains at out
  have ne : i ≠ k := by rintro rfl; omega
  have b := a k ne
  unfold Nesting.Word.Contains at b
  omega

theorem adjacent_of_isolated (no : ¬w.Separated) (iso : ∀ j, ¬w.Cross i j) :
    w.Adjacent i := by
  by_cases wrap : w.Wrap i
  · right
    intro j ne
    obtain ⟨k, hk⟩ := wrap
    rcases w.arrangement ne with a | a | a | a
    · exact False.elim (no ⟨i, k, j, hk, a.elim (fun l => Or.inr (Or.inl l)) Or.inl⟩)
    · exact a
    · exact False.elim (no ⟨i, k, j, hk, Or.inr (Or.inr a)⟩)
    · exact False.elim (iso j a)
  · left
    intro j hit
    have ne := w.hits_ne hit
    rcases w.arrangement ne with a | a | a | a
    · have li := w.ordered i
      have lj := w.ordered j
      unfold Apart at a
      unfold Nesting.Word.Hits at hit
      omega
    · exact wrap ⟨j,a⟩
    · exact w.hits_not_contained hit a
    · exact iso j a

def mixedVector (s : Choice n) : Option (Fin n) → Bit
  | none => 0
  | some i => mixedBit s i

theorem away_wrap (no : ¬w.Separated) (out : w.Outside i j) : ¬w.Wrap i := by
  rintro ⟨k,h⟩
  exact no ⟨i,k,j,h,out⟩

theorem noncross_entry (s : Choice n) (no : ¬w.Separated) (nc : ¬ w.Cross i j) :
    w.mat s (some i) (some j) = mixedBit s i * w.second (some j) +
      w.second (some i) * mixedBit s j := by
  by_cases e : i = j
  · subst j
    rw [w.diag, mul_comm, twice]
  rcases w.arrangement e with a | a | a | a
  · have ni : ¬w.Wrap i := away_wrap no (j := j) (a.elim (fun l => Or.inr (Or.inl l)) Or.inl)
    have nj : ¬w.Wrap j := away_wrap no (j := i) (a.elim Or.inl (fun l => Or.inr (Or.inl l)))
    simp [entry_apart s a, second, ni, nj]
  · have ni : w.Wrap i := ⟨j,a⟩
    have nj : ¬w.Wrap j := away_wrap no (j := i) (Or.inr (Or.inr a))
    simp [entry_nested s a, second, ni, nj]
  · have nj : w.Wrap j := ⟨i,a⟩
    have ni : ¬w.Wrap i := away_wrap no (j := j) (Or.inr (Or.inr a))
    rw [w.symmetry]
    simp [entry_nested s a, second, ni, nj]
  · exact False.elim (nc a)

theorem isolated_row (s : Choice n) (no : ¬w.Separated) (p : Option (Fin n))
    (hp : ∀ i, p = some i → w.Adjacent i) (q : Option (Fin n)) :
    w.mat s p q = mixedVector s p * w.second q + w.second p * mixedVector s q := by
  cases p <;> cases q
  · simp [second, mixedVector]
  · simp [mixedVector, second, w.base, mixedBit_eq]
  · rw [w.symmetry]; simp [mixedVector, second, w.base, mixedBit_eq]
  · exact noncross_entry s no ((hp _ rfl).isolated _)

end Diagram

end MathResearch.Chord
