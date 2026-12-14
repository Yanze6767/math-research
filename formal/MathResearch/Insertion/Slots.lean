import MathResearch.Insertion.Gaps

/-!
# Which existing rounds can accommodate a fresh letter?
-/

namespace MathResearch.Nesting.Word

open Finset
variable {n b c : ℕ} {w : Word n} {g : Gaps n}
  {X : Finset (Fin n)} {t : Fin n → ℕ}

/-- The slot test uses only the original word, a timing on it and comparisons
    with gap numbers. It never asks for a reduction of an augmented word. -/
structure Slot (w : Word n) (g : Gaps n) (X : Finset (Fin n))
    (b : ℕ) (t : Fin n → ℕ) (c : ℕ) : Prop where
  bound : c < b
  lower : ∀ x ∈ X, w.toNew g x → t x ≤ c
  upper : ∀ x ∈ X, w.fromNew g x → c ≤ t x
  center : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → w.fromNew g x → w.fromNew g y →
    c = t x → c = t y →
    Allowed (w.toNew g x) (w.toNew g y) (w.Hits x y) (w.Hits y x)
  leaf : ∀ x ∈ X, ∀ y ∈ X, w.toNew g x → w.Hits x y →
    t x = c → t x = t y →
    Allowed (w.fromNew g x) (w.Hits y x) (w.fromNew g y) (w.toNew g y)

def withNew (X : Finset (Fin n)) := insert (0 : Fin (n+1)) (X.map (Fin.succEmb n))

@[simp] theorem zero_new : (0 : Fin (n+1)) ∈ withNew X := by simp [withNew]

@[simp] theorem succ_new (x : Fin n) : x.succ ∈ withNew X ↔ x ∈ X := by
  rw [withNew, mem_insert, or_iff_right (Fin.succ_ne_zero x)]
  exact mem_map' (Fin.succEmb n)

@[simp] theorem card_new (X : Finset (Fin n)) : (withNew X).card = X.card + 1 := by
  have h : (0 : Fin (n+1)) ∉ X.map (Fin.succEmb n) := by
    rintro h
    obtain ⟨x,_,hx⟩ := mem_map.mp h
    exact Fin.succ_ne_zero x hx
  rw [withNew, card_insert_of_notMem h, card_map]

theorem Slot.extend (hs : w.Slot g X b t c) (h : w.Timing X b t) :
    (w.augment g).Timing (withNew X) b (Fin.cons c t) := by
  constructor
  · intro x
    cases x using Fin.cases with
    | zero => simpa using hs.bound
    | succ x => simpa using h.bound x
  · intro x hx y hy xy
    cases x using Fin.cases <;> cases y using Fin.cases <;>
      simp only [succ_new, augment_to, augment_from, augment_old, Fin.cons_succ,
        Fin.cons_zero] at *
    · exact le_rfl
    · exact hs.upper _ hy xy
    · exact hs.lower _ hx xy
    · exact h.order _ hx _ hy xy
  · intro x hx y hy z hz ne xy xz ey ez
    have nxy := (w.augment g).hits_ne xy
    have nxz := (w.augment g).hits_ne xz
    cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
      try contradiction
    all_goals simp only [succ_new, augment_to, augment_from, augment_old, Fin.cons_succ,
      Fin.cons_zero, ne_eq, Fin.succ_inj] at *
    · exact hs.center _ hy _ hz ne xy xz ey ez
    · exact hs.leaf _ hx _ hz xy xz ey ez
    · exact (hs.leaf _ hx _ hy xz xy ez ey).flip
    · exact h.triple _ hx _ hy _ hz ne xy xz ey ez

variable {Y : Finset (Fin (n+1))} {s : Fin (n+1) → ℕ}

def withoutNew (Y : Finset (Fin (n+1))) := univ.filter fun x : Fin n => x.succ ∈ Y

@[simp] theorem mem_without (x : Fin n) : x ∈ withoutNew Y ↔ x.succ ∈ Y := by
  simp [withoutNew]

theorem restore_with (hy : 0 ∈ Y) : withNew (withoutNew Y) = Y := by
  ext x
  cases x using Fin.cases <;> simp [hy]

theorem restore_without (hy : 0 ∉ Y) : (withoutNew Y).map (Fin.succEmb n) = Y := by
  ext x
  cases x using Fin.cases with
  | zero =>
    simp only [mem_map, mem_without, iff_false_intro hy]
    exact iff_false_intro (fun ⟨x,_,he⟩ => Fin.succ_ne_zero x he)
  | succ x =>
    have h := mem_map' (s := withoutNew Y) (Fin.succEmb n) (a := x)
    exact h.trans (mem_without x)

theorem Timing.remove (h : (w.augment g).Timing Y b s) :
    w.Timing (withoutNew Y) b (fun x => s x.succ) := by
  refine ⟨fun x hx => h.bound x.succ (mem_without _ |>.mp hx), ?_, ?_⟩
  · intro x hx y hy xy
    exact h.order _ ((mem_without _).mp hx) _ ((mem_without _).mp hy)
      ((augment_old _ _ _ _).mpr xy)
  · intro x hx y hy z hz ne xy xz ey ez
    have ht := h.triple _ ((mem_without _).mp hx) _ ((mem_without _).mp hy)
      _ ((mem_without _).mp hz) (fun e => ne (Fin.succ_inj.mp e))
      ((augment_old _ _ _ _).mpr xy) ((augment_old _ _ _ _).mpr xz) ey ez
    simpa using ht

theorem Timing.slot (h : (w.augment g).Timing Y b s) (hy : 0 ∈ Y) :
    w.Slot g (withoutNew Y) b (fun x => s x.succ) (s 0) := by
  refine ⟨h.bound _ hy,?_,?_,?_,?_⟩
  · intro x hx a
    exact h.order _ ((mem_without _).mp hx) _ hy ((augment_to _ _ _).mpr a)
  · intro x hx a
    exact h.order _ hy _ ((mem_without _).mp hx) ((augment_from _ _ _).mpr a)
  · intro x hx y hy' ne a d e f
    have ht := h.triple _ hy _ ((mem_without _).mp hx) _ ((mem_without _).mp hy')
      (fun eq => ne (Fin.succ_inj.mp eq)) ((augment_from _ _ _).mpr a)
      ((augment_from _ _ _).mpr d) e f
    simpa using ht
  · intro x hx y hy' a d e f
    have ht := h.triple _ ((mem_without _).mp hx) 0 hy _ ((mem_without _).mp hy')
      (Ne.symm (Fin.succ_ne_zero _)) ((augment_to _ _ _).mpr a)
      ((augment_old _ _ _ _).mpr d) e f
    simpa using ht

end MathResearch.Nesting.Word
