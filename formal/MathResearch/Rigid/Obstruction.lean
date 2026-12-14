import MathResearch.Rigid.Planar

/-!
# No half at genus zero

Fix a planar rotation. Unless all masks are planar, choose an
interlacing vertex and two of its neighbors. Overwriting the two
neighbor bits embeds four copies of the planar masks into all masks.
-/

namespace MathResearch.Rigid

open Chord Finset

variable {ι : Type} [Fintype ι] {D : Disk ι}

def Fiber (D : Disk ι) (g : ℕ) := {s : Mask ι // Gives D s g}

theorem fiber_count (D : Disk ι) (g : ℕ) : Nat.card (Fiber D g) = frequency D g := by
  classical
  unfold Fiber frequency
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem mask_count (ι : Type) [Fintype ι] : Nat.card (Mask ι) = 2 ^ Fintype.card ι := by
  classical
  simp [Mask, Nat.card_eq_fintype_card]

theorem full_zero (h : ∀ s, Gives D s 0) :
    frequency D 0 = 2 ^ Fintype.card ι := by
  classical
  simp [frequency,h,Mask]

private theorem bit_inj : Function.Injective bit := by decide +kernel

theorem quarter [DecidableEq ι] {i j k : ι} (ij : D.matrix i j ≠ 0)
    (ik : D.matrix i k ≠ 0) (kj : k ≠ j) :
    frequency D 0 * 4 ≤ 2 ^ Fintype.card ι := by
  classical
  have nej : i ≠ j := fun e => ij (by rw [e,D.diagonal])
  have nek : i ≠ k := fun e => ik (by rw [e,D.diagonal])
  let assign : Fiber D 0 × Bool × Bool → Mask ι :=
    fun p x => if x = j then p.2.1 else if x = k then p.2.2 else p.1.val x
  have inj : Function.Injective assign := by
    rintro ⟨⟨s,v⟩,a,b⟩ ⟨⟨t,w⟩,c,d⟩ e
    have fix : s i = t i := by simpa [assign,nej,nek] using congrFun e i
    have recover (r : ι) (hr : D.matrix i r ≠ 0) : s r = t r := by
      have same := along_edge v w hr
      rw [fix,twice] at same
      apply bit_inj
      exact (add_left_cancel (same.symm.trans (twice (bit (s r))).symm)).symm
    have st : s = t := by
      funext r
      by_cases rj : r = j
      · exact rj.symm ▸ recover j ij
      by_cases rk : r = k
      · exact rk.symm ▸ recover k ik
      simpa [assign,rj,rk] using congrFun e r
    have ac : a = c := by simpa [assign] using congrFun e j
    have bd : b = d := by simpa [assign,kj] using congrFun e k
    subst t c d
    rfl
  have le := Nat.card_le_card_of_injective assign inj
  rw [Nat.card_prod,fiber_count, mask_count] at le
  simpa [Nat.card_eq_fintype_card] using le

theorem no_half (D : Disk ι) (hn : 0 < Fintype.card ι) :
    frequency D 0 ≠ 2 ^ (Fintype.card ι - 1) := by
  classical
  intro half
  have full : 2 ^ Fintype.card ι = 2 ^ (Fintype.card ι - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have pos : 0 < 2 ^ (Fintype.card ι-1) := Nat.two_pow_pos _
  by_cases all : ∀ s, Gives D s 0
  · have := full_zero all
    omega
  have someMask : ∃ s, Gives D s 0 := by
    have pos' : 0 < frequency D 0 := by omega
    obtain ⟨s,hs⟩ := card_pos.mp pos'
    exact ⟨s,(mem_filter.mp hs).2⟩
  obtain ⟨s,h⟩ := someMask
  have anyEdge : ∃ i j, D.matrix i j ≠ 0 := by
    by_contra! empty
    exact all (fun t => (planar_coset h t).mpr (fun i j e => False.elim (e (empty i j))))
  obtain ⟨i,j,e⟩ := anyEdge
  obtain ⟨k,kj,f⟩ := another h e
  have := quarter e f kj
  omega

end MathResearch.Rigid
