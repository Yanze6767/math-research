import MathResearch.Rigid.Padding

/-!
# The word 123123

There are two planar rotations and six of genus one. This is
the order-three instance of Arredondo (2014), Theorem 4.2.
We check the count from the four turns at each vertex.
-/

namespace MathResearch.Rigid

open Chord Finset

namespace Three

def word : Disk (Fin 3) where
  slots := 6
  pos i b := if b then i.val+3 else i.val
  bounds := by intro i a; split <;> omega
  distinct := by
    intro i a j b e
    cases a <;> cases b <;> simp at e ⊢ <;> omega

theorem late {k : ℕ} (h : Free word k) : 6 ≤ k := by
  have z : 0 ≠ k := h 0 false
  have a : 1 ≠ k := h 1 false
  have b : 2 ≠ k := h 2 false
  have c : 3 ≠ k := h 0 true
  have d : 4 ≠ k := h 1 true
  have e : 5 ≠ k := h 2 true
  omega

variable (s : Mask (Fin 3))

abbrev Triple := Signal × Signal × Signal

def fourth (p : Triple) := Cycle.innerG (s 0) p.1 p.2.1
def fifth (p : Triple) := Cycle.innerH (s 0) p.1 p.2.1
def sixth (p : Triple) := Cycle.innerH (s 1) p.2.1 p.2.2

def fits (p : Triple) : Prop :=
  fifth s p = Cycle.innerG (s 1) p.2.1 p.2.2 ∧
    Turn (s 2) p.2.2 (fourth s p) (sixth s p) p.1

instance (p : Triple) : Decidable (fits s p) := by
  unfold fits Turn
  cases s 2 <;> simp <;> infer_instance

def fill (p : Triple) : Trace
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2
  | 3 => fourth s p
  | 4 => fifth s p
  | 5 => sixth s p
  | _ => p.1

theorem forced (t : Bool) (a b c d : Signal) :
    Turn t a b c d ↔ c = Cycle.innerG t a b ∧ d = Cycle.innerH t a b := by
  cases t <;> simp [Turn,Cycle.innerG,Cycle.innerH,Prod.ext_iff] <;> grind only

theorem six (f : Trace) :
    Visits word s f ↔ Turn (s 0) (f 0) (f 1) (f 3) (f 4) ∧
      Turn (s 1) (f 1) (f 2) (f 4) (f 5) ∧
      Turn (s 2) (f 2) (f 3) (f 5) (f 6) := by
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩, ?_⟩
  rintro ⟨a,b,c⟩ i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

theorem fill_valid {p : Triple} (h : fits s p) : Valid word s (fill s p) := by
  refine ⟨(six s _).mpr ?_,?_,rfl⟩
  · exact ⟨(forced _ _ _ _ _).mpr ⟨rfl,rfl⟩,(forced _ _ _ _ _).mpr ⟨h.1,rfl⟩,h.2⟩
  · intro k free
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (late free)
    rw [add_comm 6 k]
    rfl

theorem recover {f : Trace} (v : Valid word s f) :
    fits s (f 0,f 1,f 2) ∧ fill s (f 0,f 1,f 2) = f := by
  obtain ⟨a,b,c⟩ := (six s _).mp v.visits
  obtain ⟨d,e⟩ := (forced _ _ _ _ _).mp a
  obtain ⟨u,k⟩ := (forced _ _ _ _ _).mp b
  have endEq (i : ℕ) (h : 6 ≤ i) : f i = f 0 := by
    induction i,h using Nat.le_induction with
    | base => exact v.close
    | succ i l ih => exact (v.straight _ (free_late word l)).trans ih
  rw [d,k,endEq _ le_rfl] at c
  refine ⟨⟨e.symm.trans u,c⟩,?_⟩
  funext i
  by_cases h : 6 ≤ i
  · rw [endEq _ h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm 6 j]
    rfl
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact d.symm
  · exact e.symm
  · exact k.symm

def triples : Colorings word s ≃ {p : Triple // fits s p} where
  toFun f := ⟨(f.val 0,f.val 1,f.val 2),(recover _ f.property).1⟩
  invFun p := ⟨_,fill_valid _ p.property⟩
  left_inv f := Subtype.ext (recover _ f.property).2
  right_inv _ := rfl

def wanted (s : Mask (Fin 3)) : ℕ :=
  if s 0 ≠ s 1 ∧ s 1 ≠ s 2 then 5 else 3

set_option maxHeartbeats 2000000 in
private theorem enumerate : ∀ t : Mask (Fin 3),
    Fintype.card {p : Triple // fits t p} = 2 ^ wanted t := by
  decide +kernel

theorem boundary : boundaries word s = wanted s := by
  have e := Nat.card_congr (triples s)
  rw [color_count,Nat.card_eq_fintype_card,enumerate] at e
  simpa only [Nat.log_pow (by decide : 1 < 2)] using congrArg (Nat.log 2) e

theorem frequencies : frequency word 0 = 2 ∧ frequency word 1 = 6 := by
  classical
  have freq (g : ℕ) : frequency word g =
      (univ.filter fun t => 2*g + wanted t = 5).card := by
    unfold frequency
    congr 1
    ext t
    simp [Gives,boundary]
  rw [freq,freq]
  decide +kernel

end Three

end MathResearch.Rigid
