import MathResearch.Near.Skip

/-!
# Blocks with zero, one or two omissions
-/

namespace MathResearch.Near

/-- A recipe acts on the smallest omitted length. When there are two
omissions the larger one has already shifted the inside by f. -/
structure Tip where
  f : ℤ
  d : ℤ
  left : Bool
  y : ℤ
  deriving Repr

def vacant (p d y : ℤ) (left : Bool) : Set ℤ :=
  {i | (if left then i else p-1-i) ∈ gaps p d y}

def Tip.holes (t : Tip) (p : ℤ) : Set ℤ :=
  if t.d = 0 then within 0 (p-1)
  else {i | i-t.f ∈ vacant p t.d t.y t.left}

def Tip.shorts (t : Tip) : Set ℤ :=
  {d | (0 < t.d ∧ d = t.d) ∨ (t.f ≠ 0 ∧ d = 1)}

def Tip.fits (t : Tip) (p : ℤ) : List ℤ → Prop
  | [] => t.d = 0 ∧ t.f = 0
  | [a] => t.f = 0 ∧ 1 ≤ t.d ∧ t.d ≤ p ∧ t.y = (-((a-(p-1))/2))%t.d
  | [a,b] => a ≠ b ∧ (t.f = 1 ∨ t.f = -1) ∧ 2 ≤ t.d ∧ t.d ≤ p ∧
      t.y = (-((min a b-(p-1))/2))%t.d
  | _ => False

variable {p R A B d : ℤ} {H D : Set ℤ}

theorem replace_at (side : Bool) (hd : 1 ≤ d) (hp : d ≤ p) (ha : 1 ≤ A) (ha' : A ≤ R) :
    Strip p R (vacant p d ((-A)%d) side) (insert d (band p R \ {size p A})) := by
  have u := replace_left hd hp ha ha'
  cases side with
  | true => exact u
  | false =>
    constructor
    · intro i hi
      have mem : p-1-i ∈ span p R := u.inside hi
      rw [mem_span] at mem ⊢
      omega
    · apply u.fill.flip (p-1)
      intro i hi
      have b := mem_span.mp hi.1
      refine ⟨mem_span.mpr (by omega),?_⟩
      change p-1-(p-1-i) ∉ gaps p d ((-A)%d)
      rw [show p-1-(p-1-i) = i by omega]
      exact hi.2

theorem Strip.restrict {F : Set ℤ} (h : Strip p R H D) (sub : F ⊆ D) : Strip p R H F :=
  ⟨h.inside,h.fill.mono (Set.Subset.refl _) sub⟩

theorem two_ranks {t : Tip} (hd : 2 ≤ t.d) (hp : t.d ≤ p) (hf : t.f = 1 ∨ t.f = -1)
    (ha : 1 ≤ A) (hab : A < B) (hb : B ≤ R) (hy : t.y = (-A)%t.d) :
    Strip p R (t.holes p) ((band p R \ {size p A,size p B}) ∪ t.shorts) := by
  have u := replace_at t.left (d := t.d) (by omega) hp ha (R := B-1) (by omega)
  rw [← hy] at u
  have v := (u.outer (B := B) (by omega) (by omega) hf).extend (by omega) (by omega) hb
  rw [Tip.holes,if_neg (by omega : t.d ≠ 0)]
  apply v.restrict
  intro x hx
  simp only [Set.mem_union,Set.mem_diff,Set.mem_insert_iff,Set.mem_singleton_iff,
    Tip.shorts,Set.mem_setOf_eq,mem_band,size] at hx ⊢
  omega

theorem recipe {t : Tip} {l : List ℤ} (hp : 0 < p) (hr : 0 ≤ R)
    (h : t.fits p l) (inband : ∀ a ∈ l, a ∈ band p R) :
    Strip p R (t.holes p) ((band p R \ {x | x ∈ l}) ∪ t.shorts) := by
  cases l with
  | nil =>
    rw [Tip.fits] at h
    rw [Tip.holes,if_pos h.1]
    apply (plain hp hr).restrict
    simp [Tip.shorts,h.1,h.2]
  | cons a l =>
    obtain ⟨A,hA,ea⟩ := inband a List.mem_cons_self
    rw [mem_within] at hA
    cases l with
    | nil =>
      obtain ⟨hf,hd,he,hy⟩ := h
      have u := replace_at t.left hd he hA.1 hA.2
      have y : t.y = (-A)%t.d := by
        rw [hy,← ea,show (size p A-(p-1))/2 = A by unfold size;omega]
      rw [← y] at u
      rw [Tip.holes,if_neg (by omega : t.d ≠ 0),hf]
      simp only [Int.sub_zero]
      apply u.restrict
      intro x hx
      simp only [Set.mem_union,Set.mem_diff,Set.mem_setOf_eq,List.mem_singleton,
        Tip.shorts,hf,Set.mem_insert_iff,Set.mem_singleton_iff,ea] at hx ⊢
      tauto
    | cons b l =>
      cases l with
      | cons _ _ => simp [Tip.fits] at h
      | nil =>
        obtain ⟨hne,hf,hd,he,hy⟩ := h
        obtain ⟨B,hB,eb⟩ := inband b (by simp)
        rw [mem_within] at hB
        unfold size at ea eb
        have y : t.y = (-(min A B))%t.d := by
          rw [hy,show (min a b-(p-1))/2 = min A B by omega]
        have u := two_ranks hd he hf (A := min A B) (B := max A B)
          (R := R) (by omega) (by omega) (by omega) y
        apply u.restrict
        intro x hx
        simp only [Set.mem_union,Set.mem_diff,Set.mem_setOf_eq,List.mem_cons,
          List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff,size,Tip.shorts,
          mem_band] at hx ⊢
        omega

end MathResearch.Near
