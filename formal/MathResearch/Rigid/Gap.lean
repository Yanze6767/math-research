import MathResearch.Rigid.Ports

/-!
# Open words and their closures

A four-cycle is exact when a coloring is uniquely specified by
its four port signals and the realizable signals are precisely those
obeying the cycle. Closing identifies opposite sides of each cut.
-/

namespace MathResearch.Rigid

open Chord Finset

structure Gap (n : ℕ) where
  word : Disk (Fin n)
  hole : ℕ
  bound : hole < word.slots
  free : Free word hole

namespace Gap

variable {n : ℕ} (W : Gap n) (s : Mask (Fin n)) (q : Cycle)

/-- One slot is left open. Beyond the last position a trace is constant. -/
structure Open (f : Trace) : Prop where
  visits : Visits W.word s f
  straight : ∀ k, k ≠ W.hole → Free W.word k → f (k+1) = f k

structure Models : Prop where
  sound : ∀ f, W.Open s f →
    q.state (f 0) (f W.hole) (f (W.hole+1)) (f W.word.slots)
  exists_trace : ∀ a b c d, q.state a b c d → ∃ f, W.Open s f ∧
    f 0 = a ∧ f W.hole = b ∧ f (W.hole+1) = c ∧ f W.word.slots = d
  unique : ∀ f g, W.Open s f → W.Open s g → f 0 = g 0 → f W.hole = g W.hole →
    f (W.hole+1) = g (W.hole+1) → f W.word.slots = g W.word.slots → f = g

variable {W s q}

theorem Open.after {f : Trace} (v : W.Open s f) {k : ℕ} (h : W.word.slots ≤ k) :
    f k = f W.word.slots := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k le ih =>
    have free : Free W.word k := by
      intro i a
      have := W.word.bounds i a
      omega
    exact (v.straight k (ne_of_gt (lt_of_lt_of_le W.bound le)) free).trans ih

theorem valid_open {f : Trace} (v : Valid W.word s f) : W.Open s f :=
  ⟨v.visits,fun k _ => v.straight k⟩

theorem close_trace {f : Trace} (v : W.Open s f)
    (bc : f (W.hole+1) = f W.hole) (ad : f W.word.slots = f 0) : Valid W.word s f := by
  refine ⟨v.visits,?_,ad⟩
  intro k free
  by_cases e : k = W.hole
  · exact e.symm ▸ bc
  exact v.straight k e free

def closeMap (m : W.Models s q) (f : Colorings W.word s) : q.Closed :=
  ⟨(f.val 0, f.val W.hole), by
    have e := m.sound _ (valid_open f.property)
    rw [f.property.straight W.hole W.free,f.property.close] at e
    exact e⟩

theorem Models.boundary (m : W.Models s q) : boundaries W.word s = q.count := by
  have inj : Function.Injective (closeMap m) := by
    rintro ⟨f,v⟩ ⟨g,w⟩ e
    have a : f 0 = g 0 := congrArg (fun p : q.Closed => p.val.1) e
    have b : f W.hole = g W.hole := congrArg (fun p : q.Closed => p.val.2) e
    refine Subtype.ext (m.unique f g (valid_open v) (valid_open w) a b ?_ ?_)
    · rw [v.straight _ W.free, w.straight _ W.free, b]
    · rw [v.close,w.close,a]
  have surj : Function.Surjective (closeMap m) := by
    rintro ⟨⟨a,b⟩,e⟩
    obtain ⟨f,v,ha,hb,hc,hd⟩ := m.exists_trace a b b a e
    exact ⟨⟨f, close_trace v (hc.trans hb.symm) (hd.trans ha.symm)⟩,
      Subtype.ext (Prod.ext ha hb)⟩
  have e := Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)
  rw [color_count,Cycle.count_eq] at e
  simpa only [Nat.log_pow (by decide : 1 < 2)] using congrArg (Nat.log 2) e

/-- The starting layer is a single vertex, read a, gap, a. -/
def seed : Gap 1 where
  word := {
    slots := 3
    pos := fun _ a => if a then 2 else 0
    bounds := by intro i a; cases a <;> decide
    distinct := by
      intro i a j b eq
      exact ⟨Subsingleton.elim _ _,by cases a <;> cases b <;> simp_all⟩ }
  hole := 1
  bound := by decide
  free := by intro i a; cases a <;> decide +revert

theorem seed_exact (s : Mask (Fin 1)) : seed.Models s (Cycle.start (s 0)) := by
  constructor
  · intro f v
    exact (Cycle.initial _ _ _ _ _).mpr (v.visits 0)
  · intro a b c d e
    let f : Trace := fun k => if k = 0 then a else if k = 1 then b else if k = 2 then c else d
    refine ⟨f,⟨?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · intro i
      rw [Subsingleton.elim i 0]
      exact (Cycle.initial _ _ _ _ _).mp e
    · intro k ne free
      have z : 0 ≠ k := free 0 false
      have t : 2 ≠ k := free 0 true
      change k ≠ 1 at ne
      simp [f, show k + 1 ≠ 2 by omega, ne, z.symm, t.symm]
  · intro f g v w a b c d
    funext k
    by_cases h : seed.word.slots ≤ k
    · rw [v.after h,w.after h,d]
    change ¬3 ≤ k at h
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c

end Gap

end MathResearch.Rigid
