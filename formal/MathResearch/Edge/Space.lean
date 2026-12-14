import MathResearch.Edge.AtEdge

/-!
# Spans of binary vectors and the rank of a Gram matrix
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [DecidableEq V]

/-- Additivity suffices since the coefficient field has two elements. -/
structure Pairing (V : Type) [AddCommMonoid V] where
  k : V → V → Bit
  symm : ∀ x y, k x y = k y x
  add : ∀ x y z, k x (y+z) = k x y + k x z

variable (K : Pairing V) (v : ι → V)

omit [DecidableEq V] in
@[simp] theorem Pairing.right_zero (x : V) : K.k x 0 = 0 := by
  have := K.add x 0 0
  simpa using this

omit [DecidableEq V] in
@[simp] theorem Pairing.left_zero (x : V) : K.k 0 x = 0 := by
  rw [K.symm,K.right_zero]

omit [DecidableEq V] in
theorem Pairing.left_add (x y z : V) : K.k (x+y) z = K.k x z + K.k y z := by
  rw [K.symm,K.add,K.symm z x,K.symm z y]

def times (b : Bit) (x : V) := if b = 0 then 0 else x

omit [DecidableEq V] in
theorem Pairing.times (b : Bit) (x y : V) :
    K.k x (Edge.times b y) = K.k x y * b := by
  rcases (show ∀ u : Bit, u = 0 ∨ u = 1 by decide +kernel) b with rfl|rfl <;>
    simp [Edge.times]

def combo (z : ι → Bit) := ∑ i, times (z i) (v i)

def space : Finset V := univ.image (combo v)

def plus (S : Finset V) (x : V) := S ∪ S.image (fun y => x+y)

def first (t : V) : Option ι → V
  | none => t
  | some i => v i

def gram (i j : ι) := K.k (v i) (v j)

def functionals (S : Finset V) := S.image (fun y => fun x : ↥S => K.k x.val y)

def dimension (S : Finset V) := Nat.log 2 (functionals K S).card

def height (S : Finset V) := dimension K S / 2

theorem mem_space {x : V} : x ∈ space v ↔ ∃ z, combo v z = x := by simp [space]

theorem combo_mem (z : ι → Bit) : combo v z ∈ space v := (mem_space v).mpr ⟨z,rfl⟩

theorem unit_mem (i : ι) : v i ∈ space v := by
  refine (mem_space v).mpr ⟨point i 1,?_⟩
  rw [combo,sum_eq_single i]
  · simp [times,point]
  · intro j _ h
    simp [times,point,h]
  · simp

omit [DecidableEq ι] [DecidableEq V] in
theorem combo_first (t : V) (z : Form.Vector ι) :
    combo (first v t) z = times (z none) t + combo v (Form.tailBits z) := by
  simp [combo,Fintype.sum_option,first,Form.tailBits]

theorem space_first (t : V) : space (first v t) = plus (space v) t := by
  ext x
  simp only [mem_space,plus,mem_union,mem_image]
  constructor
  · rintro ⟨z,rfl⟩
    rw [combo_first]
    by_cases h : z none = 0
    · left
      exact ⟨Form.tailBits z,by simp [times,h]⟩
    · right
      exact ⟨_,⟨Form.tailBits z,rfl⟩,by simp [times,h]⟩
  · rintro (⟨z,rfl⟩|⟨_,⟨z,rfl⟩,rfl⟩)
    · exact ⟨put 0 z,by simp [combo_first,times,put]⟩
    · exact ⟨put 1 z,by simp [combo_first,times,put]⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem pairing_sum (y : V) (f : ι → V) (S : Finset ι) :
    K.k y (∑ i ∈ S, f i) = ∑ i ∈ S, K.k y (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,K.add,ih]

omit [DecidableEq ι] [DecidableEq V] in
theorem pairing_combo (z : ι → Bit) (x : V) :
    K.k x (combo v z) = ∑ i, K.k x (v i) * z i := by
  simp only [combo,pairing_sum,K.times]

omit [DecidableEq ι] [DecidableEq V] in
theorem eval_combo (z : ι → Bit) (i : ι) :
    eval (gram K v) z i = K.k (v i) (combo v z) := by
  rw [pairing_combo];rfl

theorem gram_rank : rank (gram K v) = dimension K (space v) := by
  let restrict := fun f : ↥(space v) → Bit => fun i => f ⟨_,unit_mem v i⟩
  have eq : (functionals K (space v)).image restrict = outputs (gram K v) := by
    ext y
    constructor
    · intro hy
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
      obtain ⟨z,rfl⟩ := (mem_space v).mp hx
      exact mem_outputs.mpr ⟨z,funext (eval_combo K v z)⟩
    · intro hy
      obtain ⟨z,rfl⟩ := mem_outputs.mp hy
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨_,combo_mem v z,rfl⟩,(funext (eval_combo K v z)).symm⟩
  have inj : Set.InjOn restrict ↑(functionals K (space v)) := by
    intro f hf g hg e
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    obtain ⟨y,_,rfl⟩ := mem_image.mp hg
    funext u
    change K.k u.val x = K.k u.val y
    obtain ⟨z,ez⟩ := (mem_space v).mp u.property
    rw [← ez,K.symm,K.symm _ y,pairing_combo,pairing_combo]
    refine sum_congr rfl fun i _ => ?_
    rw [K.symm x, K.symm y]
    exact congrArg (fun b => b * z i) (congrFun e i)
  rw [rank,dimension,← eq,card_image_of_injOn inj]

end MathResearch.Rigid.Edge
