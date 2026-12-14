import MathResearch.Rigid.Boundary

/-!
# Differences between the colors on the two sides of an edge

Each label contributes one bit to the change in the difference function.
Together with the two initial colors these bits determine the coloring.
This section follows the calculation in Section 3 of the manuscript.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {ι : Type} [Fintype ι] {D : Disk ι} {s : Mask ι} {f : Trace}

def bit (u : Bool) : Bit := if u then 1 else 0

def mix (a : Signal) := a.1 + a.2

/-- The four equations in boundary coordinates at an arbitrary vertex. -/
theorem turn_bits : ∀ (rev : Bool) (a b c d : Signal),
    Turn rev a b c d ↔
    mix d = mix c + (mix a + mix b) ∧
    b.1 = a.1 + (mix c + bit rev * (mix a + mix b)) ∧
    d.1 = c.1 + (mix b + bit rev * (mix a + mix b)) ∧
    a.1 + c.1 = mix c + bit rev * (mix a + mix c) := by
  unfold Turn
  decide +kernel

def side (f : Trace) (k : ℕ) := mix (f k)
def change (D : Disk ι) (f : Trace) : ι → Bit := D.changeAt (side f)

theorem Valid.bits (v : Valid D s f) (i : ι) :
    side f (D.R i + 1) = side f (D.R i) + change D f i ∧
    (f (D.L i + 1)).1 = (f (D.L i)).1 + (side f (D.R i) + bit (s i) * change D f i) ∧
    (f (D.R i + 1)).1 = (f (D.R i)).1 + (side f (D.L i + 1) + bit (s i) * change D f i) ∧
    (f (D.L i)).1 + (f (D.R i)).1 =
      side f (D.R i) + bit (s i) * (side f (D.L i) + side f (D.R i)) :=
  (turn_bits _ _ _ _ _).mp (v.visits i)

theorem Valid.recover (v : Valid D s f) : D.walk (side f 0) (change D f) = side f := by
  funext k
  induction k with
  | zero => exact D.walk_zero _ _
  | succ k ih =>
    by_cases free : ∀ i j, D.pos i j ≠ k
    · rw [D.walk_straight _ _ free, ih]
      exact congrArg mix (v.straight k free).symm
    · push_neg at free
      obtain ⟨i,b,rfl⟩ := free
      rw [D.walk_step, ih]
      cases b
      · exact twice_left _ _
      · exact (v.bits i).1.symm

abbrev Data (ι : Type) := Bit × Bit × (ι → Bit)

def encode (D : Disk ι) (s : Mask ι) (f : Colorings D s) : Data ι :=
  ((f.val 0).1, side f.val 0, change D f.val)

theorem encode_inj (D : Disk ι) (s : Mask ι) : Function.Injective (encode D s) := by
  rintro ⟨f,v⟩ ⟨g,w⟩ h
  simp only [encode, Prod.mk.injEq] at h
  obtain ⟨a,d,x⟩ := h
  have same := v.recover
  rw [d,x,w.recover] at same
  have forward (k : ℕ) : (f k).1 = (g k).1 := by
    induction k with
    | zero => exact a
    | succ k ih =>
      by_cases free : ∀ i j, D.pos i j ≠ k
      · rw [v.straight _ free, w.straight _ free, ih]
      · push_neg at free
        obtain ⟨i,b,rfl⟩ := free
        cases b
        · rw [(v.bits i).2.1, (w.bits i).2.1, ih, same, x]
        · rw [(v.bits i).2.2.1, (w.bits i).2.2.1, ih, same, x]
  apply Subtype.ext
  funext k
  have e : (f k).1 + (f k).2 = (g k).1 + (g k).2 := congrFun same.symm k
  rw [forward] at e
  exact Prod.ext (forward k) (add_left_cancel e)

theorem data_count (ι : Type) [Fintype ι] : Nat.card (Data ι) = 2^(Fintype.card ι + 2) := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [Data,Fintype.card_prod,Fintype.card_fun,Bit,ZMod.card,pow_succ]
  ac_rfl

theorem planar_iff (D : Disk ι) (s : Mask ι) :
    Gives D s 0 ↔ Function.Surjective (encode D s) := by
  classical
  letI := Fintype.ofFinite (Colorings D s)
  constructor
  · intro h
    refine ((Fintype.bijective_iff_injective_and_card (encode D s)).mpr ⟨encode_inj _ _,?_⟩).2
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        color_count, data_count]
      unfold Gives at h
      simp only [Nat.mul_zero, zero_add] at h
      rw [h]
  · intro all
    have e := Nat.card_congr (Equiv.ofBijective _ ⟨encode_inj D s,all⟩)
    rw [color_count, data_count] at e
    have := congrArg (Nat.log 2) e
    simpa [Gives,Nat.log_pow (by decide : 1 < 2)] using this

theorem realize (h : Gives D s 0) (a d : Bit) (x : ι → Bit) :
    ∃ f, Valid D s f ∧ (f 0).1 = a ∧ side f 0 = d ∧ change D f = x := by
  obtain ⟨⟨f,hf⟩,e⟩ := (planar_iff D s).mp h (a,d,x)
  exact ⟨f,hf,by simpa only [encode,Prod.mk.injEq] using e⟩

end MathResearch.Rigid
