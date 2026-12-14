import MathResearch.Near.Frame

/-!
# All admissible two-defect instances below order eight
-/

namespace MathResearch.Near.Small

abbrev Entry := ℕ × ℕ

/-- Ordered endpoint pairs with positions starting at zero. -/
def witness : ℕ → ℕ → ℕ → List Entry
  | 2, 1, 2 => []
  | 3, 2, 3 => [(0,1)]
  | 4, 2, 4 => [(0,3), (1,2)]
  | 5, 1, 5 => [(0,4), (1,3), (2,5)]
  | 5, 2, 4 => [(0,5), (1,4), (2,3)]
  | 5, 3, 5 => [(0,4), (1,2), (3,5)]
  | 6, 1, 4 => [(0,6), (1,4), (2,7), (3,5)]
  | 6, 1, 6 => [(0,5), (1,3), (2,6), (4,7)]
  | 6, 2, 3 => [(0,6), (1,5), (2,7), (3,4)]
  | 6, 2, 5 => [(0,6), (1,5), (2,3), (4,7)]
  | 6, 3, 4 => [(0,6), (1,3), (2,7), (4,5)]
  | 6, 3, 6 => [(0,5), (1,2), (3,7), (4,6)]
  | 6, 4, 5 => [(0,6), (1,4), (2,3), (5,7)]
  | 6, 5, 6 => [(0,4), (1,3), (2,5), (6,7)]
  | 7, 1, 2 => [(0,7), (1,5), (2,8), (3,6), (4,9)]
  | 7, 1, 4 => [(0,7), (1,6), (2,4), (3,9), (5,8)]
  | 7, 1, 6 => [(0,7), (1,5), (2,4), (3,8), (6,9)]
  | 7, 2, 3 => [(0,7), (1,6), (2,8), (3,4), (5,9)]
  | 7, 2, 5 => [(0,7), (1,5), (2,8), (3,4), (6,9)]
  | 7, 2, 7 => [(0,6), (1,2), (3,8), (4,7), (5,9)]
  | 7, 3, 4 => [(0,7), (1,3), (2,8), (4,9), (5,6)]
  | 7, 3, 6 => [(0,7), (1,2), (3,8), (4,6), (5,9)]
  | 7, 4, 5 => [(0,7), (1,3), (2,8), (4,5), (6,9)]
  | 7, 4, 7 => [(0,6), (1,4), (2,7), (3,5), (8,9)]
  | 7, 5, 6 => [(0,7), (1,5), (2,4), (3,6), (8,9)]
  | 7, 6, 7 => [(0,5), (1,3), (2,6), (4,7), (8,9)]
  | _, _, _ => []

abbrev correct (n a b : ℕ) (l : List Entry) :=
  (∀ e ∈ l, e.1 < e.2 ∧ e.2 < 2*n-4 ∧
    ∀ g ∈ l, (e.1 = g.1 → e = g) ∧ (e.2 = g.2 → e = g) ∧ e.1 ≠ g.2) ∧
  (∀ d ∈ List.range (n+1), 1 ≤ d → d ≠ a → d ≠ b → ∃ e ∈ l, e.2-e.1 = d)

theorem sound {n a b : ℕ} {l : List Entry} (h : correct n a b l) :
    Pack (board n) (want n a b) := by
  refine fromPairs (fun e => e ∈ l) (fun e : Entry => (e.1:ℤ)) (fun e => (e.2:ℤ))
    (fun i hi => ?_) (fun i hi j hj eq => ?_) (fun i hi j hj eq => ?_)
    (fun i hi j hj eq => ?_) ?_
  · obtain ⟨u,v,_⟩ := h.1 i hi
    simp only [board,mem_within]
    omega
  · exact ((h.1 i hi).2.2 j hj).1 (by dsimp only at eq;omega)
  · exact ((h.1 i hi).2.2 j hj).2.1 (by dsimp only at eq;omega)
  · exact ((h.1 i hi).2.2 j hj).2.2 (by dsimp only at eq;omega)
  · rintro d ⟨hd,hb,ea,eb⟩
    obtain ⟨e,he,len⟩ := h.2 d.toNat (List.mem_range.mpr (by omega)) (by omega)
      (by omega) (by omega)
    exact ⟨e,he,by simp only;omega⟩

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem complete :
    ∀ n ∈ List.range 8, ∀ a ∈ List.range (n+1), ∀ b ∈ List.range (n+1),
      1 ≤ a → a < b → (a+b)%2 = (n/2)%2 →
      ¬(a = 1 ∧ ((b = 2 ∧ (n = 3 ∨ n = 6)) ∨ (b = 3 ∧ (n = 4 ∨ n = 5)))) →
      correct n a b (witness n a b) := by decide +kernel

end MathResearch.Near.Small
