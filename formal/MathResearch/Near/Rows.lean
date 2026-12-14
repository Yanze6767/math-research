import MathResearch.Near.Scheme

/-!
# A language for the thirty pairs of categories
-/

namespace MathResearch.Near

/-- The short labels are 1 to 3. The middle odd and even labels have
categories 4 and 5. The three largest labels have categories 6 to 8. -/
def kind (n a i : ℤ) :=
  (1 ≤ i ∧ i ≤ 3 ∧ a = i) ∨
  (i = 4 ∧ 4 ≤ a ∧ a ≤ n-3 ∧ a%2 = 1) ∨
  (i = 5 ∧ 4 ≤ a ∧ a ≤ n-3 ∧ a%2 = 0) ∨
  (6 ≤ i ∧ i ≤ 8 ∧ a = n-8+i)

def works (x y : ℤ) := ∀ r s a b : ℤ, 1 ≤ r → r ≤ s → s ≤ r+1 →
  kind (r+s+6) a x → kind (r+s+6) b y → a ≠ b →
  (a+b)%2 = (r+1)%2 → Pack (board (r+s+6)) (want (r+s+6) a b)

end MathResearch.Near
