import MathResearch.Nesting

/-!
# Necessary conditions on letters removed in rounds

Keep the deletion times of those letters alone. Number rounds backwards,
so the first round has the highest number. This permits induction over
the two deletion rules without normalizing the order of the steps.
-/

namespace MathResearch.Nesting.Word

open Finset

variable {n b : ℕ} {w : Word n} {X : Finset (Fin n)} {t : Fin n → ℕ}

/-- If a round removes `x`, any other letter with an endpoint inside
`x` has gone earlier or belongs to the block deleting `x`. -/
structure Schedule (w : Word n) (X : Finset (Fin n)) (b : ℕ) (t : Fin n → ℕ) : Prop where
  bound : ∀ x ∈ X, t x < b
  order : ∀ x ∈ X, ∀ y ∈ X, w.Hits x y → t x ≤ t y
  localBlock : ∀ x ∈ X, ∃ U, w.Uniform U ∧ x ∈ U ∧
    ∀ y ∈ X, w.Hits x y → t x = t y → y ∈ U

theorem Round.subset {S R : Finset (Fin n)} (hr : w.Round S R) : R ⊆ S := by
  intro x hx
  obtain ⟨U, hu, h⟩ := (hr x).mp hx
  exact hu.2.1 h

/-- Prepend one simultaneous round. The new letters get time `b`. -/
theorem Schedule.prepend {S R : Finset (Fin n)} (h : w.Schedule X b t)
    (hr : w.Round S R) (hx : X ⊆ S \ R) :
    w.Schedule (R ∪ X) (b+1) (fun x => if x ∈ R then b else t x) := by
  have dis : ∀ x ∈ X, x ∉ R := fun x xX => (mem_sdiff.mp (hx xX)).2
  have sub : R ∪ X ⊆ S := union_subset hr.subset fun _ xX => (mem_sdiff.mp (hx xX)).1
  constructor
  · intro x hmem
    rcases mem_union.mp hmem with xR | xX
    · simp [xR]
    · rw [if_neg (dis x xX)]
      exact Nat.lt_succ_of_lt (h.bound x xX)
  · intro x hmem y hy hxy
    rcases mem_union.mp hmem with xR | xX
    · obtain ⟨U, hu, xU⟩ := (hr x).mp xR
      have yR := (hr y).mpr ⟨U, hu, hu.2.2.2 x xU y (sub hy) hxy⟩
      simp [xR, yR]
    · rw [if_neg (dis x xX)]
      rcases mem_union.mp hy with yR | yX
      · rw [if_pos yR]
        exact (h.bound x xX).le
      · rw [if_neg (dis y yX)]
        exact h.order x xX y yX hxy
  · intro x hmem
    rcases mem_union.mp hmem with xR | xX
    · obtain ⟨U, hu, xU⟩ := (hr x).mp xR
      exact ⟨U, hu.2.2.1, xU, fun y hy hxy _ => hu.2.2.2 x xU y (sub hy) hxy⟩
    · obtain ⟨U, hu, xU, last⟩ := h.localBlock x xX
      refine ⟨U, hu, xU, ?_⟩
      intro y hy hxy eq
      rw [if_neg (dis x xX)] at eq
      rcases mem_union.mp hy with yR | yX
      · rw [if_pos yR] at eq
        exact False.elim (ne_of_lt (h.bound x xX) eq)
      · rw [if_neg (dis y yX)] at eq
        exact last y yX hxy eq

/-- Cost identity for arbitrary interleavings of singles and rounds. -/
theorem Reduces.schedule {S : Finset (Fin n)} {k : ℕ} (red : w.Reduces S k) :
    ∃ (X : Finset (Fin n)) (b : ℕ) (t : Fin n → ℕ),
      X ⊆ S ∧ w.Schedule X b t ∧ k + X.card = S.card + b := by
  induction red with
  | empty =>
    refine ⟨∅, 0, fun _ => 0, Subset.rfl, ?_, rfl⟩
    constructor <;> simp
  | @single S k x hmem _ ih =>
    obtain ⟨X, b, t, hx, sched, eq⟩ := ih
    refine ⟨X, b, t, hx.trans (erase_subset x S), sched, ?_⟩
    rw [card_erase_of_mem hmem] at eq
    have : 0 < S.card := card_pos.mpr ⟨x, hmem⟩
    omega
  | @round S R k hr _ ih =>
    obtain ⟨X, b, t, hx, sched, eq⟩ := ih
    have d : Disjoint R X := disjoint_left.mpr fun _ yR yX => (mem_sdiff.mp (hx yX)).2 yR
    refine ⟨R ∪ X, b+1, _, union_subset hr.subset (hx.trans sdiff_subset),
      sched.prepend hr hx, ?_⟩
    rw [card_union_of_disjoint d]
    rw [card_sdiff_of_subset hr.subset] at eq
    have := card_le_card hr.subset
    omega

variable (w)

/-- An induced path on three letters with middle vertex `x`. -/
def Path (x y z : Fin n) : Prop :=
  w.Cross x y ∧ w.Cross x z ∧ y ≠ z ∧ ¬w.Cross y z

/-- If both `y` and `z` meet the interior of `x`, then deleting
all three at once requires a common repeat or a common return. -/
def Conflict (x y z : Fin n) : Prop :=
  w.Hits x y ∧ w.Hits x z ∧ y ≠ z ∧
  ¬ ((w.Cross x y ∧ w.Cross x z ∧ w.Cross y z) ∨
    (w.Contains x y ∧ w.Contains x z ∧ (w.Contains y z ∨ w.Contains z y)))

instance (x y z : Fin n) : Decidable (w.Path x y z) := by unfold Path; infer_instance
instance (x y z : Fin n) : Decidable (w.Conflict x y z) := by unfold Conflict; infer_instance

variable {w} {x y z : Fin n}

theorem Schedule.cross_time (h : w.Schedule X b t) (hx : x ∈ X) (hy : y ∈ X)
    (hc : w.Cross x y) : t x = t y :=
  le_antisymm (h.order x hx y hy hc.1) (h.order y hy x hx hc.2)

theorem Schedule.conflict (h : w.Schedule X b t) (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (e : t x = t y) (f : t x = t z) : ¬ w.Conflict x y z := by
  rintro ⟨xy, xz, yz, bad⟩
  obtain ⟨U, uniform, xU, near⟩ := h.localBlock x hx
  have yU := near y hy xy e
  have zU := near z hz xz f
  apply bad
  rcases uniform with rep | ret
  · exact Or.inl ⟨rep x xU y yU (w.hits_ne xy), rep x xU z zU (w.hits_ne xz),
      rep y yU z zU yz⟩
  · exact Or.inr ⟨(ret x xU y yU (w.hits_ne xy)).resolve_right (w.hits_not_contained xy),
      (ret x xU z zU (w.hits_ne xz)).resolve_right (w.hits_not_contained xz),
      ret y yU z zU yz⟩

/-- A schedule on any number of rounds excludes induced three-vertex paths.
This is the necessary direction of Arredondo's Theorem 3.1. -/
theorem Schedule.no_path (h : w.Schedule X b t) (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) : ¬ w.Path x y z := by
  rintro ⟨xy, xz, yz, neg⟩
  refine h.conflict hx hy hz (h.cross_time hx hy xy) (h.cross_time hx hz xz)
    ⟨xy.1, xz.1, yz, ?_⟩
  rintro (rep | ret)
  · exact neg rep.2.2
  · exact w.contains_not_cross ret.1 xy

end MathResearch.Nesting.Word
