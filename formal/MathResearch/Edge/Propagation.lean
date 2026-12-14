import MathResearch.Edge.Step

/-!
# Local genus-one witnesses at every gap
-/

namespace MathResearch.Rigid.Edge

open Chord Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : Disk ι} {k : ℕ}

/-- Every letter interlaces at least one other. -/
def Active (D : Disk ι) := ∀ i, ∃ j, D.matrix j i = 1

def Torus (D : Disk ι) := ∃ s : Mask ι, Gives D s 1

def HasSingle (D : Disk ι) (k : ℕ) := ∃ s : Mask ι, Unifacial D s k

def Vanishes (D : Disk ι) (k : ℕ) := ∃ s : Mask ι, cut D s k = 0

theorem cut_free (s : Mask ι) (h : Free D k) : cut D s (k+1) = cut D s k := by
  have e : straddles D (k+1) = straddles D k := by
    funext i
    simp only [straddles,Disk.L,Disk.R,Disk.before_same (h _ _)]
  rw [cut,cut,e]

theorem cut_close (D : Disk ι) (s : Mask ι) : cut D s D.slots = cut D s 0 := by
  have e : straddles D D.slots = straddles D 0 := by
    funext i
    have one (b) : before (D.pos i b) D.slots = 1 := if_pos (D.bounds i b)
    have zero (x) : before x 0 = 0 := by simp [before]
    simp [straddles,Disk.L,Disk.R,one,zero]
  rw [cut,cut,e]

theorem raise_single (act : Active D) (z : Vanishes D k) (hn : parity D ≠ 0) :
    HasSingle D (k+1) := by
  obtain ⟨s,hs⟩ := z
  by_cases hf : ∀ i b, D.pos i b ≠ k
  · exact ⟨s,(unifacial_of_zero hn ((cut_free s hf).trans hs)).1⟩
  · push_neg at hf
    obtain ⟨i,b,e⟩ := hf
    exact ⟨_,across e hs hn (act i)⟩

theorem transfer (prop : FirstProperty D) (torus : Torus D) (bound : k < D.slots)
    (somewhere : HasSingle D k) : Vanishes D k := by
  obtain ⟨s,hs⟩ := torus
  obtain ⟨m,⟨t,ht,h⟩,low⟩ := prop k bound somewhere
  have a := low 1 ⟨s,hs⟩
  have b := (cut_handles D t k ht).1.mp h
  have eq : m = 1 := by omega
  exact ⟨t,one_cut_zero h (eq ▸ ht)⟩

theorem all_gaps (act : Active D) (prop : FirstProperty D) (torus : Torus D)
    (start : ∃ k < D.slots, HasSingle D k) : ∀ j ≤ D.slots, Vanishes D j := by
  obtain ⟨k,hk,u⟩ := start
  obtain ⟨s,hs⟩ := u
  have hn := degree_nonzero hs
  have move : ∀ a, a < D.slots → HasSingle D a →
      ∀ i, a ≤ i → i < D.slots → Vanishes D i := by
    intro a ha hu i ai hi
    induction i, ai using Nat.le_induction with
    | base => exact transfer prop torus ha hu
    | succ i _ ih => exact transfer prop torus hi (raise_single act (ih (by omega)) hn)
  have last := move k hk ⟨s,hs⟩ (D.slots-1) (by omega) (by omega)
  have end0 : HasSingle D D.slots := by
    have eq : D.slots-1+1 = D.slots := by omega
    exact eq ▸ raise_single act last hn
  have start0 : HasSingle D 0 := by
    obtain ⟨u,hu⟩ := end0
    refine ⟨u,?_⟩
    rw [(cut_rank D u 0).1,← cut_close]
    exact (cut_rank D u D.slots).1.mp hu
  intro j hj
  rcases hj.eq_or_lt with rfl|lt
  · obtain ⟨u,hu⟩ := transfer prop torus (by omega : 0 < D.slots) start0
    exact ⟨u,(cut_close D u).trans hu⟩
  · exact move 0 (by omega) start0 j (Nat.zero_le _) lt

end MathResearch.Rigid.Edge
