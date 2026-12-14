import MathResearch.Insertion.Pairs
import MathResearch.Layers

/-!
# Stable words exist at every prescribed saving
-/

namespace MathResearch.Nesting.Word

open Finset
variable {n k d m : ℕ} {w : Word n} {A : Finset (Fin n)}

/-- Peel off all intervals meeting the earliest right endpoint. At most d²
    meet there. The one-round capacity of the remaining family drops by one. -/
private theorem peel_capacity (h : w.Capacity d)
    (cap : ∀ U ⊆ A, w.Round U U → U.card ≤ m) :
    A.card ≤ d*d*m := by
  induction m generalizing A with
  | zero =>
    by_contra! large
    rw [Nat.mul_zero] at large
    obtain ⟨x,hx⟩ := card_pos.mp large
    have := cap {x} (singleton_subset_iff.mpr hx) (w.round_singleton _)
    simp at this
  | succ m ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨x,hx,earliest⟩ := exists_min_image A w.r ha
      let B := A.filter fun y => w.l y < w.r x
      let C := A.filter fun y => ¬ w.l y < w.r x
      have size : B.card + C.card = A.card :=
        filter_card_add_filter_neg_card_eq_card (fun y => w.l y < w.r x)
      have left : B.card ≤ d*d := by
        apply h.at_cut (p := w.r x - 1)
        intro y hy
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
        have := earliest _ h₁
        omega
      have right : C.card ≤ d*d*m := by
        apply ih
        intro U hu hr
        have apart : ∀ i ∈ ({x} : Finset _), ∀ y ∈ U, w.r i < w.l y := by
          intro i hi y hy
          rw [mem_singleton.mp hi]
          have he := w.separate y x
          have := (mem_filter.mp (hu hy)).2
          omega
        have hd : Disjoint ({x} : Finset _) U :=
          disjoint_left.mpr fun i hi hU => (Nat.not_lt_of_ge (w.ordered i).le) (apart _ hi _ hU)
        have hs : {x} ∪ U ⊆ A :=
          union_subset (singleton_subset_iff.mpr hx) (hu.trans (filter_subset _ _))
        have hb := cap _ hs ((w.round_singleton x).union hr apart)
        rw [card_union_of_disjoint hd, card_singleton] at hb
        omega
      rw [Nat.mul_succ]
      omega
    · simp [not_nonempty_iff_eq_empty.mp ha]

theorem Capacity.cubic (h : w.Capacity d) : n ≤ d*d*d := by
  simpa using peel_capacity (A := univ) (m := d) h (fun _ _ => h _)

/-- For every saving s there is a largest possible size with saving at most s.
    At that size the saving must be exactly s and every insertion preserves
    the index. This gives arbitrarily large stable examples. -/
theorem stable_every_saving (s : ℕ) :
    ∃ n k, s+1 ≤ n ∧ ∃ w : Word n, w.HasIndex k ∧ n = k+s ∧ w.Stable k := by
  classical
  let limit := (s+1)*(s+1)*(s+1)
  let possible (n : ℕ) := ∃ (w : Word n) (k : ℕ), w.HasIndex k ∧ n ≤ k + s
  have bounded : ∀ n, possible n → n ≤ limit := by
    rintro n ⟨w,k,hk,hs⟩
    have hc : w.Capacity (s+1) := fun U hu => (hk.capacity U hu).trans (by omega)
    exact hc.cubic
  let S := (range (limit+1)).filter possible
  have mem : ∀ n, possible n → n ∈ S :=
    fun n hn => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bounded n hn)),hn⟩
  have start : s+1 ∈ S :=
    mem _ ⟨pairs (s+1),1,pairs_index (by omega),by omega⟩
  obtain ⟨n,hn,best⟩ := exists_max_image S id ⟨_,start⟩
  have large : s+1 ≤ n := best _ start
  obtain ⟨w,k,hw,hs⟩ := (mem_filter.mp hn).2
  have bigger : ∀ g : Gaps n, ∀ j, (w.augment g).HasIndex j → j+s < n+1 := by
    intro g j hj
    by_contra! hz
    have hle : n+1 ≤ n := best _ (mem _ ⟨_,_,hj,hz⟩)
    omega
  let a : Gaps n := ⟨0,0,le_rfl,Nat.zero_le _⟩
  obtain ⟨i,hi⟩ := (w.augment a).has_index
  have hlo := (insertion_bounds hw hi).1
  have hhi := bigger a i hi
  refine ⟨n,k,large,w,hw,by omega,?_⟩
  intro g j hj
  have := bigger g j hj
  omega

end MathResearch.Nesting.Word
