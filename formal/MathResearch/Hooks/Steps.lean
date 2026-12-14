import MathResearch.Hooks.Shift

/-!
# The three recursive extensions of a displaced matching
-/

namespace MathResearch.Hooks

def Swing (M h b : ℤ) : Prop :=
  Shift (fun i => 1 ≤ i ∧ i ≤ M)
        (fun i => 1 ≤ i ∧ i ≤ M+1 ∧ i ≠ h)
        (fun i => -1 ≤ i ∧ i ≤ M ∧ i ≠ b-1 ∧ i ≠ b)

namespace Swing

theorem zero (h : ℤ) : Swing (h-1) h 0 := by
  apply Shift.constant 0
  intro i hi
  omega

/-- Attach a block of b+2 ranks, two of which move back by b steps. -/
theorem attach {M h b : ℤ} (hb : 1 ≤ b) (far : b+2 < h)
    (valid : M = h+2*b-1) (sub : Swing (M-b-2) (h-b-2) b) : Swing M h b := by
  have fst : Shift (fun i => 1 ≤ i ∧ i ≤ b)
      (fun i => 3 ≤ i ∧ i ≤ b+2) (fun i => -1 ≤ i ∧ i ≤ b-2) := by
    apply Shift.constant 2
    intro i hi
    omega
  have snd : Shift (fun i => b+1 ≤ i ∧ i ≤ b+2)
      (fun i => 1 ≤ i ∧ i ≤ 2) (fun i => 2*b+1 ≤ i ∧ i ≤ 2*b+2) := by
    apply Shift.constant (-b)
    intro i hi
    omega
  have head := fst.glue snd (by intros; omega) (by intros; omega)
  unfold Swing at *
  have rest := sub.translate (b+2)
  have all := head.glue rest (by intros; omega) (by intros; omega)
  exact all.narrow (by intros; omega) (by intros; omega) (by intros; omega)

/-- Reflect a smaller configuration below the central rank. The other
ranks are fixed except for the central displacement A+1. -/
theorem even {A h b t : ℤ} (hb : 1 ≤ b) (hp : 0 ≤ t) (le : h ≤ A)
    (eq : h = 2*t+1) (count : A = b+t)
    (sub : Swing (A-1) (A+1-h) t) : Swing (2*A) h b := by
  have mid : Shift (fun i => i = A) (fun i => i = 2*A+1) (fun i => i = -1) := by
    apply Shift.constant (A+1)
    intro i hi
    omega
  have tail : Shift (fun i => A+1 ≤ i ∧ i ≤ 2*A)
      (fun i => A+1 ≤ i ∧ i ≤ 2*A) (fun i => A+1 ≤ i ∧ i ≤ 2*A) := by
    apply Shift.constant 0
    intro i hi
    omega
  have high := mid.glue tail (by intros; omega) (by intros; omega)
  unfold Swing at *
  have low := sub.reflect A 1
  have all := low.glue high (by intros; omega) (by intros; omega)
  exact all.narrow (by intros; omega) (by intros; omega) (by intros; omega)

/-- The analogous reflection in odd size uses a displacement of 1 on the tail. -/
theorem odd {A h b t : ℤ} (hb : 1 ≤ b) (hp : 1 ≤ t) (le : h ≤ A+1)
    (eq : h = 2*t) (count : A = b+t)
    (sub : Swing (A-1) (A+2-h) (t-1)) : Swing (2*A-1) h b := by
  have mid : Shift (fun i => i = A) (fun i => i = 1) (fun i => i = 2*A-1) := by
    apply Shift.constant (1-A)
    intro i hi
    omega
  have tail : Shift (fun i => A+1 ≤ i ∧ i ≤ 2*A-1)
      (fun i => A+2 ≤ i ∧ i ≤ 2*A) (fun i => A ≤ i ∧ i ≤ 2*A-2) := by
    apply Shift.constant 1
    intro i hi
    omega
  have high := mid.glue tail (by intros; omega) (by intros; omega)
  unfold Swing at *
  have low := sub.reflect A 2
  have all := low.glue high (by intros; omega) (by intros; omega)
  exact all.narrow (by intros; omega) (by intros; omega) (by intros; omega)

end Swing
end MathResearch.Hooks
