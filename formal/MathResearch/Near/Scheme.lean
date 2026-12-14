import MathResearch.Near.Close

/-!
# A finite certificate for a family of Skolem pairings
-/

namespace MathResearch.Near

open Frame

/-- The closing links include the pair of length k joining the extra
position to a vacancy. All offsets and their differences are affine. -/
structure Scheme where
  t : Frame
  k : Aff
  links : List Link

namespace Scheme

variable (u : Scheme)

abbrev hit (d : Aff) := d ∈ u.links.map u.t.length

instance (t : Tip) (i : ℤ) : Decidable (i ∈ t.shorts) := by
  unfold Tip.shorts
  simp only [Set.mem_setOf_eq]
  infer_instance

/-- All parts independent of the block sizes can be checked by reduction. -/
abbrev ready (gone : List Aff) :=
  u.t.clean u.links ∧ u.hit u.k ∧
  (u.t.widen = true → u.hit (Aff.short 4)) ∧
  (∀ i ∈ [1,2,3], Aff.short i ∈ gone ∨ i ∈ u.t.o.shorts ∨
    i ∈ u.t.e.shorts ∨ u.hit (Aff.short i)) ∧
  (∀ i ∈ [0,1,2], Aff.top i ∈ gone ∨ u.hit (Aff.top i))

abbrev removed (r s a b : ℤ) (l : List ℤ) :=
  ∀ d ∈ l, d = a ∨ d = b ∨ d = u.k.value r s

abbrev valid (r s a b : ℤ) (M N : List ℤ) :=
  (∀ d ∈ M, d ∈ band 4 r) ∧ (∀ d ∈ N, d ∈ band u.t.width (s-u.t.extra)) ∧
  u.removed r s a b M ∧ u.removed r s a b N ∧ u.t.o.fits 4 M ∧ u.t.e.fits u.t.width N

variable {u} {r s a b : ℤ} {M N : List ℤ} {gone : List Aff}

theorem given {d : Aff} (h : u.hit d) (r s : ℤ) :
    d.value r s ∈ u.t.supplies u.links r s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,hi,rfl⟩

theorem run (hr : 1 ≤ r) (hs : r ≤ s) (he : s ≤ r+1)
    (ok : u.ready gone)
    (absent : ∀ d ∈ gone, d.value r s = a ∨ d.value r s = b)
    (fits : u.valid r s a b M N) :
    Pack (board (r+s+6)) (want (r+s+6) a b) := by
  have ew : u.t.extra = 0 ∨ u.t.extra = 1 := by
    rw [Frame.extra]
    split <;> omega
  have w : u.t.width = 3+2*u.t.extra := rfl
  obtain ⟨clean,k,four,low,high⟩ := ok
  obtain ⟨om,em,rm,rn,fo,fe⟩ := fits
  have o := recipe (by decide) (by omega) fo om
  have e := recipe (by omega) (by omega) fe em
  apply (assemble hr (by omega) o e clean).mono (Set.Subset.refl _)
  rintro d ⟨h1,h2,na,nb⟩
  have use (f : Aff) (v : f.value r s = d) :
      f ∈ gone ∨ u.hit f → d ∈ u.t.supplies u.links r s := by
    rintro (z|z)
    · have g := absent _ z
      omega
    · exact v ▸ given z r s
  by_cases lt : d ≤ 3
  · have t : d ∈ [1,2,3] := by simp;omega
    rcases low d t with a|a|a|a
    · exact Or.inr (use _ (Aff.short_val _ _ _) (Or.inl a))
    · exact Or.inl (Or.inl (Or.inr a))
    · exact Or.inl (Or.inr (Or.inr a))
    · exact Or.inr (use _ (Aff.short_val _ _ _) (Or.inr a))
  by_cases ht : r+s+4 ≤ d
  · let i := d-(r+s+4)
    have t : i ∈ [0,1,2] := by simp [i];omega
    exact Or.inr (use _ (by rw [Aff.top_val];unfold i;omega) (high i t))
  by_cases wide : u.t.widen = true ∧ d = 4
  · exact Or.inr (use _ ((Aff.short_val _ _ _).trans wide.2.symm) (Or.inr (four wide.1)))
  by_cases h : d = u.k.value r s
  · exact Or.inr (h.symm ▸ given k r s)
  have vm : d ∉ M := fun z => (rm _ z).elim na (fun x => x.elim nb h)
  have vn : d ∉ N := fun z => (rn _ z).elim na (fun x => x.elim nb h)
  by_cases parity : d%2 = 1
  · exact Or.inl (Or.inl (Or.inl ⟨mem_band.mpr (by omega),vm⟩))
  · have q : u.t.extra = 0 ∨ d ≠ 4 := by
      unfold Frame.extra
      split <;> tauto
    exact Or.inl (Or.inr (Or.inl ⟨mem_band.mpr (by omega),vn⟩))

end Scheme

end MathResearch.Near
