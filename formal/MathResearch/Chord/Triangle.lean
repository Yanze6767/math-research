import MathResearch.Chord.Window

/-!
# Uniqueness for genus range {1,2}

Use the six consecutive feet as the initial repeat. Their order fixes
the rotation. Every other letter is an adjacent pair, so the induction
for the tail supplies a bijective relabeling of the whole word.
-/

namespace MathResearch.Chord.Diagram

variable {n : ℕ} {w : Diagram n} {x y z : Fin n}

private theorem from_run {a b c d e f : ℕ} (hn : 3 ≤ n) (no : ¬w.Separated)
    (core : w.Core x y z) (ha : a < 2*n) (run : Run n a b c d e f)
    (px : w.Pair x a d) (py : w.Pair y b e) (pz : w.Pair z c f) :
    w.Equivalent (standard hn) := by
  obtain ⟨p1,p2,p3,p4,p5⟩ := run
  have p0 : rot n a 0 = a := by simp [rot, ha]
  apply continue_pairs no hn (by decide) ha
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact ⟨x, by simpa only [p0, Nat.reduceAdd, p3] using px⟩
    · exact ⟨y, by simpa only [p1, Nat.reduceAdd, p4] using py⟩
    · exact ⟨z, by simpa only [p2, Nat.reduceAdd, p5] using pz⟩
  · intro i
    by_cases a' : i = x
    · exact Or.inr ⟨0,by decide,by rw [a', p0]; exact px.left⟩
    by_cases b' : i = y
    · exact Or.inr ⟨1,by decide,by rw [b', p1]; exact py.left⟩
    by_cases c' : i = z
    · exact Or.inr ⟨2,by decide,by rw [c', p2]; exact pz.left⟩
    exact Or.inl (core.2 i a' b' c')

theorem Triangular.equivalent (h : w.Triangular) (hn : 3 ≤ n) :
    w.Equivalent (standard hn) := by
  obtain ⟨x,y,z,core,xy,yz⟩ := h.sorted
  have a := cross_order core.1.1
  have b := cross_order core.1.2.1
  have c := cross_order core.1.2.2
  have order := window xy yz (show w.l z < w.r x by omega)
    (show w.r x < w.r y by omega) (show w.r y < w.r z by omega) (w.bounded z)
    (core.distance h.1) (core.turn.distance h.1) (core.turn.turn.distance h.1)
  have left (i : Fin n) : w.Pair i (w.l i) (w.r i) := Or.inl ⟨rfl,rfl⟩
  have right (i : Fin n) : w.Pair i (w.r i) (w.l i) := Or.inr ⟨rfl,rfl⟩
  rcases order with r | r | r | r | r | r
  · exact from_run hn h.1 core (w.lBound x) r (left x) (left y) (left z)
  · exact from_run hn h.1 core.turn (w.lBound y) r (left y) (left z) (right x)
  · exact from_run hn h.1 core.turn.turn (w.lBound z) r (left z) (right x) (right y)
  · exact from_run hn h.1 core (w.bounded x) r (right x) (right y) (right z)
  · exact from_run hn h.1 core.turn (w.bounded y) r (right y) (right z) (left x)
  · exact from_run hn h.1 core.turn.turn (w.bounded z) r (right z) (left x) (left y)

/-- Conjecture 3.4 on its feasible domain. The statement for one and
two chords would be false, as established by `no_small`. -/
theorem conjecture_3_4 (hn : 3 ≤ n) (ne : n ≠ 4) :
    (standard hn).Two 1 2 ∧ ∀ w : Diagram n, w.Two 1 2 → w.Equivalent (standard hn) :=
  ⟨(standard_triangular hn).range, fun _ h => (h.triangular ne).equivalent hn⟩

end MathResearch.Chord.Diagram
