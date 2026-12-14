import MathResearch.Near.Pack

/-!
# Nested pairs with a central interval of unused positions
-/

namespace MathResearch.Near

def span (p R : ℤ) := within (-R) (p-1+R)
def size (p r : ℤ) := p-1+2*r
def band (p R : ℤ) : Set ℤ := {d | ∃ r ∈ within 1 R, size p r = d}

theorem mem_span {p R i : ℤ} : i ∈ span p R ↔ -R ≤ i ∧ i ≤ p-1+R := Iff.rfl

theorem mem_band {p R d : ℤ} :
    d ∈ band p R ↔ p+1 ≤ d ∧ d ≤ p-1+2*R ∧ d%2 = (p-1)%2 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_within] at hi
    unfold size
    omega
  · intro h
    refine ⟨(d-p+1)/2,?_,?_⟩
    · rw [mem_within]
      omega
    · unfold size
      omega

/-- The central vacancies H are reserved for the closing pairs. -/
structure Strip (p R : ℤ) (H D : Set ℤ) : Prop where
  inside : H ⊆ span p R
  fill : Pack (span p R \ H) D

variable {p R A : ℤ} {H D : Set ℤ}

theorem nested {a b : ℤ} (hp : 0 < p) (ha : 0 ≤ a) :
    Pack (span p b \ span p a) (band p b \ band p a) := by
  refine fromPairs (fun i => a < i ∧ i ≤ b) (fun i => -i) (fun i => p-1+i)
    (fun i hi => ?_) (fun i hi j hj e => ?_) (fun i hi j hj e => ?_)
    (fun i hi j hj => ?_) ?_
  · simp only [Set.mem_diff,mem_span]
    omega
  · dsimp only at e
    omega
  · dsimp only at e
    omega
  · dsimp only
    omega
  · rintro d ⟨⟨i,hi,rfl⟩,he⟩
    rw [mem_within] at hi
    have lt : a < i := by
      by_contra! h
      exact he ⟨i,⟨hi.1,h⟩,rfl⟩
    exact ⟨i,⟨lt,hi.2⟩,by simp only [size];omega⟩

theorem plain (hp : 0 < p) (hr : 0 ≤ R) :
    Strip p R (within 0 (p-1)) (band p R) := by
  constructor
  · intro i hi
    rw [mem_span]
    rw [mem_within] at hi
    omega
  · apply (nested hp (a := 0) (b := R) le_rfl).mono
    · intro i hi
      simp only [Set.mem_diff,mem_span,mem_within] at hi ⊢
      omega
    · intro i hi
      exact ⟨hi,by rw [mem_band];omega⟩

theorem Strip.extend (u : Strip p A H D) (hp : 0 < p) (ha : 0 ≤ A) (le : A ≤ R) :
    Strip p R H (D ∪ (band p R \ band p A)) := by
  constructor
  · intro i hi
    have h := mem_span.mp (u.inside hi)
    rw [mem_span]
    omega
  · have h := u.fill.join (nested hp (b := R) ha) (fun _ e g => g.2 e.1)
    apply h.mono _ (Set.Subset.refl _)
    rintro i (hi|hi)
    · have v := mem_span.mp hi.1
      exact ⟨mem_span.mpr (by omega),hi.2⟩
    · exact ⟨hi.1,fun e => hi.2 (u.inside e)⟩

/-- If the first missing rank is B, the two adjacent slots replacing
it slide the entire inner construction by one unit. -/
theorem Strip.outer {B f : ℤ} (u : Strip p (B-1) H D)
    (hp : 0 < p) (hb : 1 ≤ B) (hf : f = 1 ∨ f = -1) :
    Strip p B {x | x-f ∈ H} (insert 1 D) := by
  let i := if f = 1 then -B else p-2+B
  have t : (i = -B ∧ f = 1) ∨ (i = p-2+B ∧ f = -1) := by
    unfold i
    split <;> omega
  have h := u.fill.shift (Q := {x | x-f ∈ span p (B-1) \ H}) f
    (fun j hj => by
      change f+j-f ∈ span p (B-1) \ H
      rwa [show f+j-f = j by omega])
  have pair : Pack {i,i+1} {1} := by
    simpa only [show i+1-i = 1 by omega] using Pack.single i (i+1)
  constructor
  · intro j hj
    have v := mem_span.mp (u.inside hj)
    rw [mem_span]
    omega
  · have w := pair.join h (by
      intro j hj hk
      have v := mem_span.mp hk.1
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
      omega)
    apply w.mono
    · intro j hj
      rcases hj with g|⟨a,b⟩
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at g
        refine ⟨mem_span.mpr (by omega), fun k => ?_⟩
        have v := mem_span.mp (u.inside k)
        omega
      · rw [mem_span] at a
        exact ⟨mem_span.mpr (by omega),b⟩
    · simp

end MathResearch.Near
