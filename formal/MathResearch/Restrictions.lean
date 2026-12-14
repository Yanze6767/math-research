import MathResearch.Cut

/-!
# Restriction and the savings inequality

An embedding of alphabets that preserves the endpoint order transports
blocks, hence rounds, and then entire reductions. Isolating the smaller
alphabet by single deletions proves monotonicity of the number of saved
steps. Compare Arredondo's Lemma 3.3 in the 2014 thesis.
-/

namespace MathResearch.Nesting.Word

open Finset

variable {m n k : ℕ} {v : Word m} {w : Word n} {e : Fin m ↪ Fin n}

/-- All relations used to recognize blocks agree on the smaller alphabet. -/
structure Restriction (v : Word m) (w : Word n) (e : Fin m ↪ Fin n) : Prop where
  hit : ∀ i j, w.Hits (e i) (e j) ↔ v.Hits i j
  nest : ∀ i j, w.Contains (e i) (e j) ↔ v.Contains i j

theorem Restriction.block (h : v.Restriction w e) {S U : Finset (Fin m)} :
    w.Block (S.map e) (U.map e) ↔ v.Block S U := by
  simp only [Block, Uniform, Cross, map_nonempty, map_subset_map, forall_mem_map,
    ne_eq, EmbeddingLike.apply_eq_iff_eq, h.hit, h.nest, mem_map']

theorem Restriction.round (h : v.Restriction w e) {S R : Finset (Fin m)} (hr : v.Round S R) :
    w.Round (S.map e) (R.map e) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨U, hu, hmem⟩ := (hr i).mp hi
    exact ⟨U.map e, h.block.mpr hu, mem_map_of_mem e hmem⟩
  · rintro ⟨U, hu, hx⟩
    let V := S.filter fun i => e i ∈ U
    have eq : V.map e = U := by
      ext y
      constructor
      · intro hy
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
        exact (mem_filter.mp hj).2
      · intro hy
        obtain ⟨j, hj, rfl⟩ := mem_map.mp (hu.2.1 hy)
        exact mem_map_of_mem e (mem_filter.mpr ⟨hj, hy⟩)
    rw [← eq] at hu hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact mem_map_of_mem e ((hr i).mpr ⟨V, h.block.mp hu, hi⟩)

theorem Restriction.lift (h : v.Restriction w e) {S : Finset (Fin m)} (r : v.Reduces S k) :
    w.Reduces (S.map e) k := by
  induction r with
  | empty => simpa using (Reduces.empty (w := w))
  | single hx _ ih =>
    rw [map_erase] at ih
    exact Reduces.single (mem_map_of_mem e hx) ih
  | round hr _ ih =>
    rw [map_sdiff] at ih
    exact Reduces.round (h.round hr) ih

/-- Renumber positions by counting retained positions strictly below them. -/
def rank (P : Finset ℕ) (x : ℕ) := (P.filter (· < x)).card

theorem rank_lt_card {P : Finset ℕ} {x : ℕ} (hx : x ∈ P) : rank P x < P.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => lt_irrefl x (mem_filter.mp (h hx)).2⟩

theorem rank_strict {P : Finset ℕ} {x y : ℕ} (hx : x ∈ P) (lt : x < y) :
    rank P x < rank P y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨m, a⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m, lt_trans a lt⟩
  · intro h
    exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx, lt⟩))).2

theorem rank_order {P : Finset ℕ} {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) :
    rank P x < rank P y ↔ x < y := by
  refine ⟨fun h => ?_, rank_strict hx⟩
  rcases lt_trichotomy x y with a | a | a
  · exact a
  · subst y; exact False.elim (lt_irrefl _ h)
  · exact False.elim (lt_asymm h (rank_strict hy a))

theorem rank_inj {P : Finset ℕ} {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P)
    (eq : rank P x = rank P y) : x = y := by
  rcases lt_trichotomy x y with a | a | a
  · exact False.elim ((rank_strict hx a).ne eq)
  · exact a
  · exact False.elim ((rank_strict hy a).ne eq.symm)

theorem restrict (w : Word n) (e : Fin m ↪ Fin n) : ∃ v, Restriction v w e := by
  let L := (univ : Finset (Fin m)).image (fun i => w.l (e i))
  let R := (univ : Finset (Fin m)).image (fun i => w.r (e i))
  let P := L ∪ R
  have lmem (i) : w.l (e i) ∈ P :=
    mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i)))
  have rmem (i) : w.r (e i) ∈ P :=
    mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ i)))
  have size : P.card ≤ 2 * m := by
    have a : L.card ≤ m := by simpa using (card_image_le (s := univ) (f := fun i => w.l (e i)))
    have b : R.card ≤ m := by simpa using (card_image_le (s := univ) (f := fun i => w.r (e i)))
    exact (card_union_le L R).trans (by omega)
  let v : Word m := {
    l := fun i => rank P (w.l (e i))
    r := fun i => rank P (w.r (e i))
    ordered := fun i => rank_strict (lmem i) (w.ordered (e i))
    bounded := fun i => lt_of_lt_of_le (rank_lt_card (rmem i)) size
    left_unique := fun i j he =>
      e.injective (w.left_unique _ _ (rank_inj (lmem i) (lmem j) he))
    right_unique := fun i j he =>
      e.injective (w.right_unique _ _ (rank_inj (rmem i) (rmem j) he))
    separate := fun i j he => w.separate _ _ (rank_inj (lmem i) (rmem j) he)
  }
  refine ⟨v, ?_, ?_⟩
  · intro i j
    simp only [Hits, v, rank_order (lmem i) (lmem j), rank_order (lmem j) (rmem i),
      rank_order (lmem i) (rmem j), rank_order (rmem j) (rmem i)]
  · intro i j
    simp only [Contains, v, rank_order (lmem i) (lmem j), rank_order (rmem j) (rmem i)]

theorem has_index (w : Word n) : ∃ k, w.HasIndex k := by
  classical
  have h : ∃ k, w.Reduces univ k := ⟨_, w.pad Reduces.empty (empty_subset univ)⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩

theorem HasIndex.positive (h : w.HasIndex k) (hn : 0 < n) : 0 < k := by
  by_contra z
  have zero : k = 0 := by omega
  have live : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa)
  have empty : ∀ S, w.Reduces S 0 → S = ∅ := by
    intro S r
    cases r
    rfl
  exact live.ne_empty (empty univ (zero ▸ h.1))

theorem HasIndex.restrict (h : w.HasIndex k) (hm : m ≤ n) :
    ∃ (v : Word m) (j : ℕ), v.HasIndex j ∧ k + m ≤ n + j := by
  obtain ⟨v, sub⟩ := w.restrict (Fin.castLEEmb hm)
  obtain ⟨j, hv⟩ := v.has_index
  have bound := h.2 _ (w.pad (sub.lift hv.1) (subset_univ _))
  simp only [card_univ, card_map, Fintype.card_fin] at bound
  exact ⟨v, j, hv, by omega⟩

end MathResearch.Nesting.Word
