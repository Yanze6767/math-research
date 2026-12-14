import MathResearch.Chord.Tail

/-!
# Six consecutive triangle endpoints

Order the three left endpoints. Pairwise crossing puts the right
endpoints in the same order, after all the left endpoints. Each
opposite pair is at cyclic distance at most three in one direction.
At most one of the six gaps can then contain any other position.
-/

namespace MathResearch.Chord.Diagram

variable {n : ℕ} {w : Diagram n} {x y z : Fin n}

def Core (w : Diagram n) (x y z : Fin n) : Prop :=
  w.Triangle x y z ∧ ∀ i, i ≠ x → i ≠ y → i ≠ z → w.Adjacent i

theorem Core.flip (h : w.Core x y z) : w.Core y x z :=
  ⟨⟨cross_rev h.1.1, h.1.2.2, h.1.2.1⟩, fun i a b c => h.2 i b a c⟩

theorem Core.turn (h : w.Core x y z) : w.Core y z x :=
  ⟨⟨h.1.2.2, cross_rev h.1.1, cross_rev h.1.2.1⟩, fun i a b c => h.2 i c a b⟩

theorem Triangular.sorted (h : w.Triangular) :
    ∃ x y z, w.Core x y z ∧ w.l x < w.l y ∧ w.l y < w.l z := by
  obtain ⟨x,y,z,tri,adj⟩ := h.2
  have core : w.Core x y z := ⟨tri,adj⟩
  have a := mt (w.left_unique x y) (crossed_ne tri.1)
  have b := mt (w.left_unique x z) (crossed_ne tri.2.1)
  have c := mt (w.left_unique y z) (crossed_ne tri.2.2)
  rcases lt_or_gt_of_ne a with xy | yx
  · rcases lt_or_gt_of_ne c with yz | zy
    · exact ⟨x,y,z,core,xy,yz⟩
    · rcases lt_or_gt_of_ne b with xz | zx
      · exact ⟨x,z,y,core.flip.turn,xz,zy⟩
      · exact ⟨z,x,y,core.turn.turn,zx,xy⟩
  · rcases lt_or_gt_of_ne b with xz | zx
    · exact ⟨y,x,z,core.flip,yx,xz⟩
    · rcases lt_or_gt_of_ne c with yz | zy
      · exact ⟨y,z,x,core.turn,yz,zx⟩
      · exact ⟨z,y,x,core.turn.flip,zy,yx⟩

theorem Core.distance (h : w.Core x y z) (no : ¬w.Separated) :
    w.r x ≤ w.l x + 3 ∨ 2*n + w.l x ≤ w.r x + 3 := by
  have close := short_arc no x {y,z} (by
    intro i c
    by_contra e
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at e
    exact (h.2 i (crossed_ne c).symm e.1 e.2).isolated x (cross_rev c))
  simpa [crossed_ne h.1.2.2, Nat.add_assoc] using close

/-- Six positions with no omitted slot, allowing a wrap at the cut. -/
def Run (n a b c d e f : ℕ) : Prop :=
  rot n a 1 = b ∧ rot n a 2 = c ∧ rot n a 3 = d ∧ rot n a 4 = e ∧ rot n a 5 = f

set_option maxHeartbeats 2000000 in
theorem window {a b c d e f : ℕ} (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (ef : e < f) (fn : f < 2*n)
    (ad : d ≤ a+3 ∨ 2*n+a ≤ d+3)
    (be : e ≤ b+3 ∨ 2*n+b ≤ e+3)
    (cf : f ≤ c+3 ∨ 2*n+c ≤ f+3) :
    Run n a b c d e f ∨ Run n b c d e f a ∨ Run n c d e f a b ∨
    Run n d e f a b c ∨ Run n e f a b c d ∨ Run n f a b c d e := by
  rcases ad with ad | ad <;> rcases be with be | be <;> rcases cf with cf | cf
  · left; unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · right; right; right; right; right
    unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · left; unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · right; right; right; right; left
    unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · right; left
    unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · left; unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · right; right; left
    unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega
  · right; right; right; left
    unfold Run; refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold rot <;> split <;> omega

end MathResearch.Chord.Diagram
