import MathResearch.Near.Coverage
import MathResearch.Near.Small
import MathResearch.Near.Necessary

/-!
# Perfect Skolem sets with two missing distances, Nordh (2005), Conjecture 9
-/

namespace MathResearch.Near

/-- Sufficiency includes the empty word at n = 2. -/
theorem sufficient {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n)
    (h : parity n a b) (no : ¬exceptional n a b) : solvable n a b := by
  apply from_pack ha hab hb
  rcases lt_or_ge n 8 with t|t
  · exact Small.sound (Small.complete n (List.mem_range.mpr t)
      a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ha hab h no)
  · exact large t ha hab hb h

/-- Use modulus four, as required by Corollary 7 in Nordh's preprint.
The four excluded distance sets are {3}, {2,4}, {2,4,5} and {3,4,5,6}. -/
theorem conjecture_9 {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    (∃ w : Skolem.Word (n-2), Skolem.Perfect w ∧ Skolem.letters w = lengths n a b) ↔
    (((n%4 = 0 ∨ n%4 = 1) ∧ a%2 = b%2) ∨
     ((n%4 = 2 ∨ n%4 = 3) ∧ a%2 ≠ b%2)) ∧
    ¬(a = 1 ∧ ((b = 2 ∧ (n = 3 ∨ n = 6)) ∨ (b = 3 ∧ (n = 4 ∨ n = 5)))) := by
  rw [← parity_iff]
  exact ⟨necessary ha hab hb,fun h => sufficient ha hab hb h.1 h.2⟩

/-- Reid and Shalaby (2006), Conjecture 3, holds from order seven on. -/
theorem reid_shalaby {n a b : ℕ} (hn : 7 ≤ n) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    solvable n a b ↔ parity n a b := by
  exact ⟨fun h => (necessary ha hab hb h).1,
    fun h => sufficient ha hab hb h (by unfold exceptional;omega)⟩

end MathResearch.Near
