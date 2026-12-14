import MathResearch.Chord.Slots

/-!
# Standard representatives

The word of width m starts with two identical runs of m distinct
letters and continues with doubled fresh letters. Use width one for
Uₙ and width three for T Uₙ₋₃. An equivalence here uses only rotation
and relabeling. Reversal is unnecessary in the uniqueness proof.
-/

namespace MathResearch.Chord.Diagram

variable {n m : ℕ}

/-- The standard representative on n chords, with an initial repeat
of width m. The hypothesis is needed to bound the right endpoints. -/
def standard (hm : m ≤ n) : Diagram n where
  l := fun i => if i.val < m then i.val else 2*i.val
  r := fun i => if i.val < m then i.val+m else 2*i.val+1
  ordered := by intro i; split <;> omega
  bounded := by intro i; split <;> omega
  left_unique := by intro i j h; apply Fin.ext; split_ifs at h <;> omega
  right_unique := by intro i j h; apply Fin.ext; split_ifs at h <;> omega
  separate := by intro i j; split_ifs <;> omega

theorem standard_simple (hm : m ≤ n) : ¬(standard hm).Separated := by
  rintro ⟨i,j,_,⟨a,b⟩,_⟩
  simp only [standard] at a b
  split_ifs at a b <;> omega

theorem adjacent_of_unit {w : Diagram n} {i : Fin n} (e : w.r i = w.l i + 1) :
    w.Adjacent i := by
  left
  intro j hit
  unfold Nesting.Word.Hits at hit
  omega

theorem standard_paired (hn : 1 ≤ n) : (standard hn).Paired := by
  intro i
  apply adjacent_of_unit
  simp only [standard]
  split <;> omega

theorem standard_triangular (hn : 3 ≤ n) : (standard hn).Triangular := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  refine ⟨standard_simple hn, a, b, c, ?_, ?_⟩
  · simp [Triangle, Nesting.Word.Cross, Nesting.Word.Hits, standard, a, b, c]
  · intro i ha hb hc
    have h : ¬ i.val < 3 := by
      have hi : i.val ≠ 0 := fun e => ha (Fin.ext e)
      have hj : i.val ≠ 1 := fun e => hb (Fin.ext e)
      have hk : i.val ≠ 2 := fun e => hc (Fin.ext e)
      omega
    exact adjacent_of_unit (by simp [standard, h])

/-- Advance p steps from a cut s, with at most one turn. -/
def rot (n s p : ℕ) : ℕ :=
  if s + p < 2*n then s + p else s + p - 2*n

def Equivalent (w v : Diagram n) : Prop :=
  ∃ s < 2*n, ∃ e : Fin n ≃ Fin n, ∀ i,
    w.Pair (e i) (rot n s (v.l i)) (rot n s (v.r i))

theorem rot_lt {s p : ℕ} (hs : s < 2*n) (hp : p < 2*n) : rot n s p < 2*n := by
  unfold rot
  split <;> omega

theorem rot_unique {s p q : ℕ} (_hs : s < 2*n) (hp : p < 2*n) (hq : q < 2*n)
    (e : rot n s p = rot n s q) : p = q := by
  unfold rot at e
  split_ifs at e <;> omega

theorem equivalent_of_pairs {w v : Diagram n} {s : ℕ} (hs : s < 2*n)
    (h : ∀ i, ∃ j, w.Pair j (rot n s (v.l i)) (rot n s (v.r i))) : w.Equivalent v := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  have inj : Function.Injective f := by
    intro i j e
    have pair := hf i
    rw [e] at pair
    rcases (hf j).other pair.left with a | a
    · exact v.left_unique _ _ (rot_unique hs (v.lBound i) (v.lBound j) a)
    · exact False.elim (v.separate _ _ (rot_unique hs (v.lBound i) (v.bounded j) a))
  exact ⟨s,hs,Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩,hf⟩

end MathResearch.Chord.Diagram
