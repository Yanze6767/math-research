import MathResearch.Edge.Model

/-!
# Propagating integer weights through two choices at a time
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {α ι V : Type} [DecidableEq α] [AddCommMonoid V] [DecidableEq V]

/-- We use only the weights at the listed keys. -/
structure Weights (α : Type) where
  keys : Finset α
  mass : α → ℕ

namespace Weights

def start (a : α) : Weights α := ⟨{a},fun _ => 1⟩

def score (w : Weights α) (f : α → ℕ) := ∑ x ∈ w.keys, w.mass x * f x

def moved (w : Weights α) (g : α → α) (y : α) :=
  ∑ x ∈ w.keys with g x = y, w.mass x

/-- Both contributions count even if their destinations agree. -/
def push (w : Weights α) (g h : α → α) : Weights α where
  keys := w.keys.image g ∪ w.keys.image h
  mass y := w.moved g y + w.moved h y

omit [DecidableEq α] in
theorem start_score (a : α) (f : α → ℕ) : (start a).score f = f a := by simp [score,start]

theorem moved_sum {w : Weights α} (f : α → ℕ) (g : α → α) {s : Finset α}
    (incl : ∀ x ∈ w.keys, g x ∈ s) :
    ∑ y ∈ s, w.moved g y * f y = ∑ x ∈ w.keys, w.mass x * f (g x) := by
  rw [← sum_fiberwise_of_maps_to incl (fun x => w.mass x * f (g x))]
  refine sum_congr rfl fun y _ => ?_
  rw [moved,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem push_score (w : Weights α) (f : α → ℕ) (g h : α → α) :
    (w.push g h).score f = w.score (fun x => f (g x) + f (h x)) := by
  have a : ∀ x ∈ w.keys, g x ∈ (w.push g h).keys :=
    fun _ hx => mem_union_left _ (mem_image_of_mem g hx)
  have b : ∀ x ∈ w.keys, h x ∈ (w.push g h).keys :=
    fun _ hx => mem_union_right _ (mem_image_of_mem h hx)
  change ∑ y ∈ (w.push g h).keys, (w.moved g y + w.moved h y) * f y = _
  simp only [add_mul,sum_add_distrib,moved_sum f g a,moved_sum f h b]
  simp [score,mul_add,sum_add_distrib]

end Weights

def advance (w : Weights (Finset V)) (p : Bool → V) : Weights (Finset V) :=
  w.push (fun S => plus S (p false)) (fun S => plus S (p true))

def build (p : ι → Bool → V) : List ι → Weights (Finset V)
  | [] => Weights.start {0}
  | i::l => advance (build p l) (p i)

theorem score_step (p : ι → Bool → V) (i : ι) (l : List ι) (f : Finset V → ℕ) :
    (build p (i::l)).score f =
    (build p l).score fun S => f (plus S (p i false)) + f (plus S (p i true)) :=
  Weights.push_score _ _ _ _

end MathResearch.Rigid.Edge
