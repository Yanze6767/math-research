import MathResearch.Hooks.Shift

/-!
# Moving two vacancies inward by two ranks each
-/

namespace MathResearch.Hooks

/-- Both endpoint ranks and the intervening progression, extended by
one rank at each end. -/
def Relay (x y i : ℤ) : Prop :=
  i = x ∨ i = y ∨ (x-1 ≤ i ∧ i ≤ y+1 ∧ (i-x)%2 = 1)

/-- The same progression, with the two endpoints replaced. -/
def Changed (x y i : ℤ) : Prop :=
  i = x-2 ∨ i = y+2 ∨ (x-1 ≤ i ∧ i ≤ y+1 ∧ (i-x)%2 = 1)

def transfer (x y i : ℤ) : ℤ :=
  if i ≤ x then -1 else if y ≤ i then 1 else if (i-x)%4 = 1 then 2 else -2

set_option maxHeartbeats 600000 in
theorem relay {x y : ℤ} (lt : x < y) (gap : (y-x)%4 = 0) :
    Shift (Relay x y) (Changed x y) (Relay x y) := by
  refine ⟨transfer x y,?_,?_,?_⟩
  · intro i hi
    unfold transfer Relay Changed at *
    split_ifs <;> omega
  · intro i hi j hj e
    unfold transfer Relay at *
    split_ifs at e <;> omega
  · intro i hi j hj e
    unfold transfer Relay at *
    split_ifs at e <;> omega

/-- The test used to leave all ranks of a relay untouched. -/
theorem avoids {x y d r : ℤ} (hd : Even d) (hr : Even (r-x))
    (hx : ¬ d ∣ x-r) (hy : ¬ d ∣ y-r) {i : ℤ} (hi : Relay x y i) :
    ¬ d ∣ i-r := by
  rcases hi with rfl|rfl|⟨_,_,odd⟩
  · exact hx
  · exact hy
  rintro ⟨k,e⟩
  obtain ⟨z,hz⟩ := hd
  obtain ⟨t,ht⟩ := hr
  rw [hz,add_mul] at e
  omega

end MathResearch.Hooks
