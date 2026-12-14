import MathResearch.Langford.Slots

/-!
# One track of nested pairs produces a progression of distances
-/

namespace MathResearch.Langford

open Near

def progression (a b : ℤ) : Set ℤ :=
  {d | a ≤ d ∧ d < b ∧ d%2 = a%2}

variable {i j k : ℕ} {P Q : Set ℤ} {s t : Slot} {d e : Lin} {ss rs : List Slot}

/-- Match two equally wide slots in reverse order. The starting distance
is the inner separation, including the jump to the first point on the right. -/
theorem reverse_pair (same : s.width = t.width)
    (gap : (s.start.add s.width).add d = t.start.add (Lin.num 1))
    (sep : ∀ x ∈ region i j k s, x ∉ region i j k t) :
    Pack (region i j k s ∪ region i j k t)
      (progression (d.atN i j k) ((d.add s.width.double).atN i j k)) := by
  let A := s.start.atN i j k
  let B := t.start.atN i j k
  let W := s.width.atN i j k
  have hd : A + W + d.atN i j k = B + 1 := by
    have g := congrArg (fun l : Lin => l.atN i j k) gap
    simpa only [Lin.at_add,Lin.at_num,Nat.cast_one] using g
  have hl (u : ℤ) (hu : 0 ≤ u ∧ u < W) : A+W-1-u ∈ region i j k s := by
    change A ≤ _ ∧ _ ≤ A+W-1
    omega
  have hr (u : ℤ) (hu : 0 ≤ u ∧ u < W) : B+u ∈ region i j k t := by
    simp only [region,mem_within,← same]
    change B ≤ B+u ∧ B+u ≤ B+W-1
    omega
  refine Near.fromPairs (fun u => 0 ≤ u ∧ u < W)
    (fun u => A+W-1-u) (fun u => B+u)
    (fun u hu => ⟨Or.inl (hl u hu),Or.inr (hr u hu)⟩)
    (by intro u _ v _ e; dsimp only at e; omega)
    (by intro u _ v _ e; dsimp only at e; omega) ?_ ?_
  · intro u hu v hv h
    dsimp only at h
    exact sep _ (hl u hu) (h.symm ▸ hr v hv)
  · rintro x ⟨lo,hi,m⟩
    rw [Lin.at_add,Lin.at_double] at hi
    change x < d.atN i j k + 2*W at hi
    exact ⟨(x-d.atN i j k)/2,by omega,by dsimp only; omega⟩

/-- Remove the slots at two successive indices, then advance by twice the width. -/
def run : List (ℕ × ℕ) → Lin → List Slot → Option (Lin × List Slot)
  | [], a, pool => some (a,pool)
  | (l,r) :: tail, a, pool => do
    let (x,left) ← pop l pool
    let (y,right) ← pop r left
    if x.width = y.width ∧ (x.start.add x.width).add a = y.start.add (Lin.num 1) then
      run tail (a.add x.width.double) right
    else none

/-- The points in Q remain available after this track. -/
def Leftover (i j k : ℕ) (P : Set ℤ) (ss : List Slot) (D : Set ℤ) : Prop :=
  ∃ Q, Q ⊆ P ∧ Free i j k Q ss ∧ Pack (P \ Q) D

theorem track {ops : List (ℕ × ℕ)} (he : run ops d ss = some (e,rs))
    (h : Free i j k P ss) :
    Leftover i j k P rs (progression (d.atN i j k) (e.atN i j k)) := by
  induction ops generalizing P ss d with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨P,Set.Subset.rfl,h,(Pack.empty _).mono Set.Subset.rfl ?_⟩
    rintro _ ⟨a,b,_⟩
    omega
  | cons pair ops ih =>
    obtain ⟨l,r⟩ := pair
    cases hx : pop l ss with
    | none => simp [run,hx] at he
    | some pair =>
      obtain ⟨x,xs⟩ := pair
      cases hy : pop r xs with
      | none => simp [run,hx,hy] at he
      | some pair =>
        obtain ⟨y,ys⟩ := pair
        simp only [run,hx,hy,Option.bind_eq_bind,Option.bind_some] at he
        split at he
        · rename_i eq
          obtain ⟨mx,fx⟩ := extract hx h
          obtain ⟨my,fy⟩ := extract hy fx
          obtain ⟨Q,sub,rest,fill⟩ := ih he fy
          have one := reverse_pair eq.1 eq.2 (i := i) (j := j) (k := k)
            (fun _ a b => (my b).2 a)
          have both := one.join fill (by
            rintro z (u|u) v
            · exact v.1.1.2 u
            · exact v.1.2 u)
          refine ⟨Q,fun z hz => (sub hz).1.1,rest,both.mono ?_ ?_⟩
          · rintro z ((hx|hy)|hz)
            · exact ⟨mx hx,fun a => (sub a).1.2 hx⟩
            · exact ⟨(my hy).1,fun a => (sub a).2 hy⟩
            · exact ⟨hz.1.1.1,hz.2⟩
          · rintro z ⟨u,v,m⟩
            simp only [progression,Set.mem_union,Set.mem_setOf_eq,Lin.at_add,Lin.at_double]
            omega
        · contradiction

end MathResearch.Langford
