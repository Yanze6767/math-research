import MathResearch.Langford.Branches

/-!
# Four parameterizations and their residue classes
-/

namespace MathResearch.Langford

/-- The constant term fixes the residue of each independent parameter.
The remaining three entries are its increments at steps of four. -/
def start : ℕ → ℕ → ℕ → ℕ → Family
  | 0, x, y, z =>
    ⟨⟨2+x+z,4,0,4⟩,⟨5+2*x+y+2*z,8,4,8⟩,⟨1+z,0,0,4⟩⟩
  | 1, x, y, z =>
    ⟨⟨1+x+z,4,0,4⟩,⟨2+2*x+y+2*z,8,4,8⟩,⟨1+2*x+z,8,0,4⟩⟩
  | 2, x, y, z =>
    ⟨⟨1+x,4,0,0⟩,⟨3+2*x+y+z,8,4,4⟩,⟨2+2*x+z,8,0,4⟩⟩
  | _, x, y, _ =>
    ⟨⟨1+x,4,0,0⟩,⟨1+2*x+y,8,4,0⟩,⟨1+2*x+y,8,4,0⟩⟩

def Required (f : Family) : Prop := parity f.a.c f.n.c f.r.c → f.works

def Complete (s : ℕ) : Prop :=
  ∀ x y z : ℕ, x < 4 → y < 4 → z < 4 → Required (start s x y z)

/-- A small elimination rule for combining the checked residue classes. -/
theorem four {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (x : ℕ) (hx : x < 4) : P x := by
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> assumption

variable {a n r : ℕ}

theorem pick {s : ℕ} (h : Complete s) (x y z : ℕ) (hp : parity a n r)
    (a0 : (start s (x%4) (y%4) (z%4)).a.atN (x/4) (y/4) (z/4) = a)
    (n0 : (start s (x%4) (y%4) (z%4)).n.atN (x/4) (y/4) (z/4) = n)
    (r0 : (start s (x%4) (y%4) (z%4)).r.atN (x/4) (y/4) (z/4) = r) :
    place a n r := by
  have key := h (x%4) (y%4) (z%4) (by omega) (by omega) (by omega)
  apply key _ _ _ _ _ _ _ a0 n0 r0
  have fix (p : Lin) (t : ℕ) (e : p.atN (x/4) (y/4) (z/4) = t)
      (f : p.u%4 = 0 ∧ p.v%4 = 0 ∧ p.w%4 = 0) : p.c%4 = t%4 := by
    have mul (u v : ℕ) (hu : u%4 = 0) : (u:ℤ)*v%4 = 0 := by
      rw [Int.mul_emod,show (u:ℤ)%4 = 0 by omega]
      simp
    have h1 := mul _ (x/4) f.1
    have h2 := mul _ (y/4) f.2.1
    have h3 := mul _ (z/4) f.2.2
    unfold Lin.atN at e
    omega
  have ha := fix _ _ a0 (by unfold start; split <;> simp)
  have hn := fix _ _ n0 (by unfold start; split <;> simp)
  have hr := fix _ _ r0 (by unfold start; split <;> simp)
  unfold parity at hp ⊢
  split_ifs at * <;> omega

theorem positive_offset (c0 : Complete 0) (c1 : Complete 1) (c2 : Complete 2)
    (c3 : Complete 3) (ha : 0 < a) (hr : 0 < r) (hrn : r ≤ n)
    (hp : parity a n r) (hd : density a n r) : place a n r := by
  unfold density at hd
  by_cases e : r = n
  · apply pick c3 (a-1) (n+1-2*a) 0 hp <;> simp [start,Lin.atN] <;> omega
  by_cases h : r < a
  · apply pick c0 (a-r-1) (n-2*a-1) (r-1) hp <;> simp [start,Lin.atN] <;> omega
  by_cases h' : r < 2*a
  · apply pick c1 (r-a) (n-2*a) (2*a-r-1) hp <;> simp [start,Lin.atN] <;> omega
  · apply pick c2 (a-1) (n-r-1) (r-2*a) hp <;> simp [start,Lin.atN] <;> omega

theorem sufficient (c0 : Complete 0) (c1 : Complete 1) (c2 : Complete 2)
    (c3 : Complete 3) (ha : 0 < a) (hn : 0 < n) (hr : r ≤ n)
    (hp : parity a n r) (hd : density a n r) : place a n r := by
  by_cases h : r = 0
  · subst r
    have ph : parity (a+1) n n := by
      unfold parity at hp ⊢
      split at hp <;> split <;> omega
    have dh : density (a+1) n n := by unfold density at hd ⊢; omega
    have full := positive_offset c0 c1 c2 c3 (by omega) hn le_rfl ph dh
    apply Near.Pack.mono full Set.Subset.rfl
    rintro d ⟨u,v,w⟩
    simp only [Set.mem_setOf_eq]
    omega
  exact positive_offset c0 c1 c2 c3 ha (by omega) hr hp hd

end MathResearch.Langford
