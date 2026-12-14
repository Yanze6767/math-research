import MathResearch.Chord.Standard

/-!
# Continuing after an initial repeat

Once the first repeat has been read, all remaining chords are adjacent.
The new pair cannot point backwards, since the preceding position is
already paired. Induction determines every remaining pair.
-/

namespace MathResearch.Chord.Diagram

variable {n s m : ℕ} {w : Diagram n}

private theorem forward {i : ℕ} (lo : 0 < i) (hi : i < n) (hs : s < 2*n)
    (no : ¬ w.Separated)
    (adj : ∀ x, w.Foot x (rot n s (2*i)) → w.Adjacent x)
    (prev : ∃ p < 2*i-1, ∃ j, w.Pair j (rot n s p) (rot n s (2*i-1))) :
    ∃ x, w.Pair x (rot n s (2*i)) (rot n s (2*i+1)) := by
  obtain ⟨x,hx⟩ := w.occupied _ (rot_lt hs (show 2*i < 2*n by omega))
  have dist := (adj x hx).distance no
  have bound := w.bounded x
  have order := w.ordered x
  obtain ⟨p, hp, j, last⟩ := prev
  have back : ¬w.Foot x (rot n s (2*i-1)) := by
    intro e
    have same := last.right.unique e
    subst j
    rcases last.other hx with q | q
    · have := rot_unique hs (by omega) (by omega) q
      omega
    · have := rot_unique hs (by omega) (by omega) q
      omega
  refine ⟨x, ?_⟩
  unfold Foot at hx back
  unfold Pair
  unfold rot at hx back ⊢
  split_ifs at hx back ⊢ <;> omega

/-- Obtain the rotated standard word from the first repeat and the
adjacency of every label not already in the first repeat. -/
theorem continue_pairs (no : ¬w.Separated) (hm : m ≤ n) (pos : 0 < m) (hs : s < 2*n)
    (start : ∀ i < m, ∃ x, w.Pair x (rot n s i) (rot n s (i+m)))
    (rest : ∀ x, w.Adjacent x ∨ ∃ p < 2*m, w.Foot x (rot n s p)) :
    w.Equivalent (standard hm) := by
  have adj (i : ℕ) (lo : m ≤ i) (hi : i < n) (x) (foot : w.Foot x (rot n s (2*i))) :
      w.Adjacent x := by
    rcases rest x with h | ⟨p,hp,old⟩
    · exact h
    · have prior (j : ℕ) (hj : j < m) (e : p = j ∨ p = j+m) : False := by
        obtain ⟨y,pair⟩ := start j hj
        have yFoot : w.Foot y (rot n s p) := by
          rcases e with rfl | rfl
          · exact pair.left
          · exact pair.right
        have := old.unique yFoot
        subst y
        rcases pair.other foot with q | q
        · have := rot_unique hs (by omega) (by omega) q
          omega
        · have := rot_unique hs (by omega) (by omega) q
          omega
      by_cases e : p < m
      · exact False.elim (prior p e (Or.inl rfl))
      · exact False.elim (prior (p-m) (by omega) (Or.inr (by omega)))
  have tailPairs (i : ℕ) (lo : m ≤ i) (hi : i < n) :
      ∃ x, w.Pair x (rot n s (2*i)) (rot n s (2*i+1)) := by
    induction i, lo using Nat.le_induction with
    | base =>
      apply forward pos hi hs no (adj m le_rfl hi)
      refine ⟨m-1, by omega, ?_⟩
      rw [show 2*m-1 = m-1+m by omega]
      exact start _ (by omega)
    | succ i lo ih =>
      apply forward (by omega) hi hs no (adj (i+1) (by omega) hi)
      refine ⟨2*i, by omega, ?_⟩
      rw [show 2*(i+1)-1 = 2*i+1 by omega]
      exact ih (by omega)
  apply equivalent_of_pairs hs
  intro i
  by_cases small : i.val < m
  · simpa only [standard, if_pos small] using start i.val small
  · simpa only [standard, if_neg small] using tailPairs i.val (by omega) i.isLt

theorem Paired.equivalent (h : w.Paired) (hn : 1 ≤ n) : w.Equivalent (standard hn) := by
  let x : Fin n := ⟨0,hn⟩
  have size := w.bounded x
  have li := w.lBound x
  rcases (h x).distance h.simple with close | ⟨left,right⟩
  · apply continue_pairs h.simple hn (by decide) li _ (fun i => Or.inl (h i))
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨x, Or.inl (by unfold rot; split_ifs <;> omega)⟩
  · apply continue_pairs h.simple hn (by decide) size _ (fun i => Or.inl (h i))
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨x, Or.inr (by unfold rot; split_ifs <;> omega)⟩

/-- Conjecture 3.3 for nonempty diagrams. The canonical word has the
range, and every diagram with the range is a rotation and relabeling. -/
theorem conjecture_3_3 (hn : 1 ≤ n) (ne : n ≠ 2) :
    (standard hn).Two 0 1 ∧ ∀ w : Diagram n, w.Two 0 1 → w.Equivalent (standard hn) :=
  ⟨(standard_paired hn).range hn, fun _ h => (h.paired ne).equivalent hn⟩

end MathResearch.Chord.Diagram
