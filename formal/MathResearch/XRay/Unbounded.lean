import MathResearch.XRay.Runs
import MathResearch.XRay.Doubly

/-!
# The adjacency conjecture at the end of Section 3 of Bebeacua et al. (2005)
-/

namespace MathResearch.XRay

open Finset

/-- The conjecture on p. 5 of arXiv:math/0506334v1, using zero-based coordinates. -/
def adjacency := ∀ n : ℕ, 0 < n → ∀ p : Perm n, degeneracy p = 1 →
  ∀ s : ℕ, s+3 ≤ 2*n-1 → ¬run p s 3

theorem counterexample :
    degeneracy (perm 2) = 1 ∧ run (perm 2) 10 3 := ⟨unique 2,long_run 2⟩

theorem refutation : ¬adjacency := fun h =>
  h 9 (by decide) (perm 2) counterexample.1 10 (by decide) counterexample.2

/-- Runs can be arbitrarily long, even with the board size fixed as a
linear function of the requested length. -/
theorem unbounded (k : ℕ) (hk : 0 < k) :
    ∃ p : Perm (4*k-3), degeneracy p = 1 ∧
    ∃ s : ℕ, s+k ≤ 2*(4*k-3)-1 ∧ run p s k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [show 4*(m+1)-3 = 4*m+1 by omega]
  exact ⟨perm m,unique m,5*m,by omega,long_run m⟩

end MathResearch.XRay
