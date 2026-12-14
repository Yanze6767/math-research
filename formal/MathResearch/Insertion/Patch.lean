import MathResearch.Insertion.Stability

/-!
# Small certificates for coverage by a single final round
-/

namespace MathResearch.Nesting.Word

open Finset
/-! In a patch the fresh endpoints vary independently between two pairs
    of gaps. None of the retained old endpoints changes sides. -/

variable {n k : ℕ} {w : Word n}

instance (w : Word n) (g : Gaps n) (x : Fin n) : Decidable (w.fromNew g x) := by
  unfold fromNew
  infer_instance

instance (w : Word n) (g : Gaps n) (x : Fin n) : Decidable (w.toNew g x) := by
  unfold toNew
  infer_instance

instance (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    Decidable (Allowed a b c d) := by
  unfold Allowed
  infer_instance

structure Patch (n : ℕ) where
  start : Gaps n
  stopP : ℕ
  stopQ : ℕ
  labels : List (Fin n)

def Patch.inside (r : Patch n) (p q : ℕ) :=
  r.start.p ≤ p ∧ p ≤ r.stopP ∧ r.start.q ≤ q ∧ q ≤ r.stopQ

instance (r : Patch n) (p q : ℕ) : Decidable (r.inside p q) := by
  unfold Patch.inside
  infer_instance

def Patch.fixed (r : Patch n) (i : ℕ) :=
  (i < r.start.p ∨ r.stopP ≤ i) ∧ (i < r.start.q ∨ r.stopQ ≤ i)

instance (r : Patch n) (i : ℕ) : Decidable (r.fixed i) := by
  unfold Patch.fixed
  infer_instance

def Patch.valid (r : Patch n) (w : Word n) (k : ℕ) :=
  r.labels.Nodup ∧ k + r.labels.length = n+1 ∧
  ∀ x ∈ r.labels, r.fixed (w.l x) ∧ r.fixed (w.r x) ∧
  ∀ y ∈ r.labels,
    (x ≠ y → w.fromNew r.start x → w.fromNew r.start y →
      Allowed (w.toNew r.start x) (w.toNew r.start y) (w.Hits x y) (w.Hits y x)) ∧
    (w.toNew r.start x → w.Hits x y →
      Allowed (w.fromNew r.start x) (w.Hits y x) (w.fromNew r.start y) (w.toNew r.start y)) ∧
    ∀ z ∈ r.labels, y ≠ z → w.Hits x y → w.Hits x z →
      Allowed (w.Hits y x) (w.Hits z x) (w.Hits y z) (w.Hits z y)

set_option synthInstance.maxSize 1024 in
instance (r : Patch n) (w : Word n) (k : ℕ) : Decidable (r.valid w k) := by
  unfold Patch.valid
  infer_instance

theorem Patch.cover {r : Patch n} (h : r.valid w k) {g : Gaps n}
    (hin : r.inside g.p g.q) : w.Covered k g := by
  have eq : ∀ x ∈ r.labels, (w.fromNew g x ↔ w.fromNew r.start x) ∧
      (w.toNew g x ↔ w.toNew r.start x) := by
    intro x hx
    obtain ⟨a,b,_⟩ := h.2.2 x hx
    unfold Patch.fixed at a b
    unfold Patch.inside at hin
    unfold fromNew toNew
    omega
  refine ⟨r.labels.toFinset,1,fun _ => 0,⟨?_,?_⟩,0,?_⟩
  · refine ⟨by simp,by simp,?_⟩
    intro x hx y hy z hz ne xy xz _ _
    exact (h.2.2 x (List.mem_toFinset.mp hx)).2.2 y (List.mem_toFinset.mp hy)
      |>.2.2 z (List.mem_toFinset.mp hz) ne xy xz
  · rw [List.toFinset_card_of_nodup h.1]
    exact h.2.1
  · refine ⟨by decide,by simp,by simp,?_,?_⟩
    · intro x hx y hy ne a b _ _
      rw [List.mem_toFinset] at hx hy
      rw [(eq _ hx).2,(eq _ hy).2]
      exact ((h.2.2 _ hx).2.2 _ hy).1 ne ((eq _ hx).1.mp a) ((eq _ hy).1.mp b)
    · intro x hx y hy a b _ _
      rw [List.mem_toFinset] at hx hy
      rw [(eq _ hx).1,(eq _ hy).1,(eq _ hy).2]
      exact ((h.2.2 _ hx).2.2 _ hy).2.1 ((eq _ hx).2.mp a) b

theorem stable_by_patches (hw : w.HasIndex k) (L : List (Patch n))
    (h : ∀ r ∈ L, r.valid w k)
    (cover : ∀ p q : Fin (2*n+1), p.val ≤ q.val → ∃ r ∈ L, r.inside p.val q.val) :
    w.Stable k := by
  apply (question_one hw).mpr
  intro g
  obtain ⟨r,hr,hin⟩ := cover ⟨g.p, Nat.lt_succ_of_le (g.order.trans g.bound)⟩
    ⟨g.q, Nat.lt_succ_of_le g.bound⟩ g.order
  exact Patch.cover (h r hr) hin

end MathResearch.Nesting.Word
