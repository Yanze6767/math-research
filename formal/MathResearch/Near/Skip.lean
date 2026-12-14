import MathResearch.Near.Strip

/-!
# Replacing an arbitrary rank by a prescribed short distance
-/

namespace MathResearch.Near

/-- At a skipped rank A replace the long pair by a short pair on
the left. Along the same residue class below A move both ends by d. -/
def lo (A d r : ℤ) :=
  if r < A ∧ r % d = A % d then d-r else -r

def hi (p A d r : ℤ) :=
  if r = A then d-r
  else if r < A ∧ r % d = A % d then p-1+r+d else p-1+r

/-- The move closes one central vacancy and opens one farther out. -/
def gaps (p d y : ℤ) : Set ℤ :=
  {i | (0 ≤ i ∧ i ≤ p-1 ∧ i ≠ y) ∨ i = p-1+d-y}

variable {p R A d r s : ℤ}

theorem rank_gap (h : r < A) (eq : r%d = A%d) : r+d ≤ A := by
  by_contra! lt
  have a := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at a
  omega

theorem lo_inj (hd : 1 ≤ d) (e : lo A d r = lo A d s) : r = s := by
  unfold lo at e
  split_ifs at e with a b b
  · omega
  · have t : s = r-d := by omega
    exact (b ⟨by omega,by rw [t,Int.sub_emod_right,a.2]⟩).elim
  · have t : r = s-d := by omega
    exact (a ⟨by omega,by rw [t,Int.sub_emod_right,b.2]⟩).elim
  · omega

theorem hi_inj (hd : 1 ≤ d) (hp : d ≤ p) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (e : hi p A d r = hi p A d s) : r = s := by
  have aux {i j : ℤ} (u : i < A ∧ i%d = A%d) (v : ¬(j < A ∧ j%d = A%d))
      (z : j ≠ A) (g : i+d = j) : False := by
    have b := rank_gap u.1 u.2
    exact v ⟨by omega,by rw [← g,Int.add_emod_right,u.2]⟩
  unfold hi at e
  split_ifs at e with u v a b c <;> try omega
  all_goals
    exfalso
    first
    | exact aux (i := r) (j := s) (by assumption) (by assumption) (by assumption) (by omega)
    | exact aux (i := s) (j := r) (by assumption) (by assumption) (by assumption) (by omega)

theorem separate (hd : 1 ≤ d) (hp : d ≤ p) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    lo A d r ≠ hi p A d s := by
  intro h
  by_cases e : s = A
  · subst s
    rw [hi,if_pos rfl,lo] at h
    split at h
    · omega
    · rename_i n
      have t : r = A-d := by omega
      exact n ⟨by omega,by rw [t,Int.sub_emod_right]⟩
  · unfold lo hi at h
    split_ifs at h <;> omega

theorem y_mod (h : r%d = A%d) (hr : 1 ≤ r) (small : r ≤ d) :
    (-A)%d = d-r := by
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  have f : (-A)%d = (-r)%d := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show -A - -r = r-A by omega,eq]
  rw [f,← Int.add_emod_right (-r) d,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem lo_mem (hd : 1 ≤ d) (hp : d ≤ p) (hr : 1 ≤ r) (hr' : r ≤ R) :
    lo A d r ∈ span p R \ gaps p d ((-A)%d) := by
  have y := Int.emod_nonneg (-A) (by omega : d ≠ 0)
  have z := Int.emod_lt_of_pos (-A) (by omega : 0 < d)
  simp only [Set.mem_diff,mem_span,gaps,Set.mem_setOf_eq]
  rw [lo]
  split
  · rename_i h
    by_cases h' : r ≤ d
    · rw [y_mod h.2 hr h']
      omega
    · omega
  · omega

theorem hi_mem (hd : 1 ≤ d) (hp : d ≤ p) (ha : 1 ≤ A) (ha' : A ≤ R) (hr : 1 ≤ r) (hr' : r ≤ R) :
    hi p A d r ∈ span p R \ gaps p d ((-A)%d) := by
  have y := Int.emod_nonneg (-A) (by omega : d ≠ 0)
  have z := Int.emod_lt_of_pos (-A) (by omega : 0 < d)
  simp only [Set.mem_diff,mem_span,gaps,Set.mem_setOf_eq]
  rw [hi]
  split
  · subst r
    by_cases h' : A ≤ d
    · rw [y_mod rfl hr h']
      omega
    · omega
  split
  · rename_i h
    have u := rank_gap h.1 h.2
    omega
  · rename_i n u
    have t : r ≠ d-(-A)%d := by
      intro e
      have q : r%d = A%d := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,e,
          show d-(-A)%d-A = (-A-(-A)%d)+d by omega,Int.add_emod_right]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod (-A) d).symm
      by_cases a : A ≤ d
      · have b := y_mod (A := A) rfl (by omega) a
        omega
      · exact u ⟨by omega,q⟩
    omega

theorem replace_left (hd : 1 ≤ d) (hp : d ≤ p) (ha : 1 ≤ A) (ha' : A ≤ R) :
    Strip p R (gaps p d ((-A)%d)) (insert d (band p R \ {size p A})) := by
  constructor
  · intro i h
    have y := Int.emod_nonneg (-A) (by omega : d ≠ 0)
    have z := Int.emod_lt_of_pos (-A) (by omega : 0 < d)
    have b : d-(-A)%d ≤ A := by
      by_cases h' : A ≤ d
      · rw [y_mod rfl ha h']
        omega
      omega
    simp only [gaps,Set.mem_setOf_eq] at h
    rw [mem_span]
    omega
  refine fromPairs (fun i => 1 ≤ i ∧ i ≤ R) (lo A d) (hi p A d)
    (fun i h => ⟨lo_mem hd hp h.1 h.2,hi_mem hd hp ha ha' h.1 h.2⟩)
    (fun _ _ _ _ e => lo_inj hd e)
    (fun _ hi _ hj e => hi_inj hd hp hi.1 hj.1 e)
    (fun _ hi _ hj => separate hd hp hi.1 hj.1) ?_
  rintro l (rfl|⟨⟨i,h,rfl⟩,ne⟩)
  · refine ⟨A,⟨ha,ha'⟩,?_⟩
    rw [lo,if_neg (by omega),hi,if_pos rfl]
    omega
  · refine ⟨i,h,?_⟩
    have n : i ≠ A := fun e => ne (by rw [e];rfl)
    rw [hi,if_neg n,lo]
    unfold size
    split <;> omega

end MathResearch.Near
