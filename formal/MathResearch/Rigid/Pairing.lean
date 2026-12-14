import MathResearch.Rigid.Obstruction
import MathResearch.Rigid.Layers

/-!
# Pairing the masks at the least feasible order

The final layer has two distinguished vertices. Reversing both
orders is an involution with one boundary in one member of a pair
and three in the other. Counting all masks proves equal frequencies.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {ι : Type} [Fintype ι] {D : Disk ι} {m n : ℕ} {τ : Mask ι → Mask ι}

structure Matched (D : Disk ι) (m : ℕ) (τ : Mask ι → Mask ι) : Prop where
  inv : Function.Involutive τ
  pair : ∀ s, (Gives D s m ∧ Gives D (τ s) (m+1)) ∨
    (Gives D s (m+1) ∧ Gives D (τ s) m)

theorem unique_genus {s : Mask ι} {p q : ℕ} (h : Gives D s p) (k : Gives D s q) :
    p = q := by
  unfold Gives at *
  omega

theorem Matched.balanced (h : Matched D m τ) (hn : 0 < Fintype.card ι) :
    Balanced D m := by
  classical
  let A := univ.filter fun s : Mask ι => Gives D s m
  let B := univ.filter fun s : Mask ι => Gives D s (m+1)
  have left (s) : s ∈ A ↔ Gives D s m := by simp [A]
  have right (s) : s ∈ B ↔ Gives D s (m+1) := by simp [B]
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro s a b
    have := unique_genus ((left _).mp a) ((right _).mp b)
    omega
  have all : A ∪ B = univ := by
    ext s
    rw [mem_union,left,right,iff_true_intro (mem_univ _),iff_true]
    exact (h.pair s).imp And.left And.left
  have bij : A.image τ = B := by
    ext s
    rw [mem_image, right]
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases h.pair t with p | p
      · exact p.2
      · have := unique_genus ((left _).mp ht) p.1
        omega
    · intro b
      refine ⟨τ s,(left _).mpr ?_,h.inv s⟩
      rcases h.pair s with p | p
      · have := unique_genus p.1 b
        omega
      exact p.2
  have eq : A.card = B.card := by rw [← bij,card_image_of_injective _ h.inv.injective]
  have total : A.card + B.card = 2^(Fintype.card ι-1)*2 := by
    rw [← card_union_of_disjoint dis,all,card_univ,← pow_succ,Nat.sub_add_cancel hn]
    simp [Mask]
  change A.card = _ ∧ B.card = _
  omega

namespace Gap

def chain : (m : ℕ) → Gap (2*m+1)
  | 0 => seed
  | m+1 => (chain m).extend

theorem chain_models (m : ℕ) (s : Mask (Fin (2*m+1))) :
    ∃ q, (chain m).Models s q := by
  induction m with
  | zero => exact ⟨_,seed_exact s⟩
  | succ m ih =>
    obtain ⟨q,h⟩ := ih (rest (rest s))
    exact ⟨_,h.extend⟩

def flip (s : Mask (Fin (n+2))) : Mask (Fin (n+2)) :=
  Fin.cons (α := fun _ => Bool) (!s 0)
    (Fin.cons (α := fun _ => Bool) (!(rest s 0)) (rest (rest s)))

@[simp] theorem flip_first (s : Mask (Fin (n+2))) : flip s 0 = !s 0 := by
  simp [flip]

@[simp] theorem flip_second (s : Mask (Fin (n+2))) : rest (flip s) 0 = !(rest s 0) := by
  simp [flip,rest]

@[simp] theorem flip_rest (s : Mask (Fin (n+2))) :
    rest (rest (flip s)) = rest (rest s) := by
  funext i
  simp [flip,rest]

theorem flip_inv : Function.Involutive (@flip n) := by
  intro s
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => change rest (flip (flip s)) 0 = rest s 0; simp
    | succ i => change rest (rest (flip (flip s))) i = _; rw [flip_rest,flip_rest]; rfl

theorem matched_chain (m : ℕ) : Matched (chain (m+1)).word (m+1) flip := by
  refine ⟨flip_inv,?_⟩
  intro s
  obtain ⟨q,prev⟩ := chain_models m (rest (rest s))
  have other : (chain m).Models (rest (rest (flip s))) q := by rw [flip_rest]; exact prev
  have r : (chain (m+1)).Models s (q.advance (rest s 0) (s 0)) := prev.extend
  have t : (chain (m+1)).Models (flip s)
      (q.advance (rest (flip s) 0) (flip s 0)) := other.extend
  simp only [Gives,Fintype.card_fin,r.boundary,t.boundary,flip_second,flip_first]
  have e := q.pair (rest s 0) (s 0)
  omega

end Gap

end MathResearch.Rigid
