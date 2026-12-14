import MathResearch.Near.Rows1
import MathResearch.Near.Rows2
import MathResearch.Near.Rows3
import MathResearch.Near.Rows4

/-!
# Every pair of omitted distances of the right parity is covered
-/

namespace MathResearch.Near

theorem classify {n a : ℤ} (lo : 1 ≤ a) (hi : a ≤ n) :
    ∃ x : ℤ, 1 ≤ x ∧ x ≤ 8 ∧ kind n a x := by
  by_cases small : a ≤ 3
  · exact ⟨a,lo,by omega,Or.inl ⟨lo,small,rfl⟩⟩
  by_cases high : n-2 ≤ a
  · exact ⟨a-n+8,by omega,by omega,by unfold kind;omega⟩
  by_cases odd : a%2 = 1
  · exact ⟨4,by decide,by decide,by unfold kind;omega⟩
  · exact ⟨5,by decide,by decide,by unfold kind;omega⟩

theorem same_kind {x : ℤ} (ho : x ≠ 4) (he : x ≠ 5) : works x x := by
  intro r s a b _ _ _ ha hb h _
  unfold kind at ha hb
  omega

theorem table {x y : ℤ} (l : 1 ≤ x) (u : y ≤ 8) (b : x ≤ y) : works x y := by
  have a : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact same_kind (by decide) (by decide)
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
  · have h : y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact same_kind (by decide) (by decide)
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
  · have h : y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact same_kind (by decide) (by decide)
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
  · have h : y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact row44
    · exact row45
    · exact row46
    · exact row47
    · exact row48
  · have h : y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact row55
    · exact row56
    · exact row57
    · exact row58
  · have h : y = 6 ∨ y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl|rfl
    · exact same_kind (by decide) (by decide)
    · exact row67
    · exact row68
  · have h : y = 7 ∨ y = 8 := by omega
    rcases h with rfl|rfl
    · exact same_kind (by decide) (by decide)
    · exact row78
  · have h : y = 8 := by omega
    rcases h with rfl
    · exact same_kind (by decide) (by decide)

theorem cover (r s a b : ℤ) (hr : 1 ≤ r) (hs : r ≤ s) (he : s ≤ r+1)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ r+s+6)
    (h : (a+b)%2 = (r+1)%2) : Pack (board (r+s+6)) (want (r+s+6) a b) := by
  obtain ⟨x,lo,up,u⟩ := classify ha (hab.le.trans hb)
  obtain ⟨y,lo',up',v⟩ := classify (ha.trans hab.le) hb
  rcases le_total x y with xy|yx
  · exact table lo up' xy _ _ _ _ hr hs he u v hab.ne h
  · have t := table lo' up yx _ _ _ _ hr hs he v u hab.ne' (by omega)
    apply t.mono (Set.Subset.refl _)
    exact fun _ e => ⟨e.1,e.2.1,e.2.2.2,e.2.2.1⟩

theorem large {n a b : ℕ} (hn : 8 ≤ n) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n)
    (h : (a+b)%2 = (n/2)%2) : Pack (board n) (want n a b) := by
  let r := (n:ℤ)/2-3
  let s := (n:ℤ)-6-r
  have e : (n:ℤ) = r+s+6 := by unfold s;omega
  rw [e]
  have er : r = (n:ℤ)/2-3 := rfl
  apply cover <;> omega

end MathResearch.Near
