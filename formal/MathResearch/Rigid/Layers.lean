import MathResearch.Rigid.Append

/-!
# Induction on the number of layers

At each extension the open word is modeled exactly by the
updated four-cycle. The assertion includes a reconstruction of
every internal edge color and uniqueness of that reconstruction.
-/

namespace MathResearch.Rigid.Gap

open Chord Finset

variable {n : ℕ} {W : Gap n} {s : Mask (Fin (n+2))} {q : Cycle}

private theorem decode_layer (m : W.Models (rest (rest s)) q) {f : Trace}
    (v : W.extend.Open s f) :
    let a := f 0
    let d := f W.word.slots
    let e := f (W.word.slots+1)
    let x := f (W.word.slots+4)
    let r := rest s 0
    let t := s 0
    let b := f W.hole
    let c := f (W.hole+1)
    (q.advance r t).state a d e x ∧ b = q.oldB r t a d e x ∧
      c = q.oldC r t a d e x ∧ f (W.word.slots+2) = Cycle.innerG r b c ∧
      f (W.word.slots+3) = Cycle.innerH r b c := by
  obtain ⟨w,c,p,_⟩ := (W.open_extend _ _).mp v
  have prev := m.sound _ w
  rw [trim_le _ (Nat.zero_le _),trim_le _ W.bound.le,
    trim_le _ W.bound,trim_le _ le_rfl] at prev
  exact (q.transfer _ _ _ _ _ _ _ _ _ _).mp ⟨prev,c,p⟩

def prolong (p : ℕ) (f : Trace) (e g h x : Signal) : Trace :=
  fun i => if i ≤ p then f i else if i = p+1 then e else if i = p+2 then g
    else if i = p+3 then h else x

theorem prolong_le (f : Trace) (e g h x : Signal) {p i : ℕ} (hi : i ≤ p) :
    prolong p f e g h x i = f i := if_pos hi

theorem trim_prolong {t : Mask (Fin n)} {f : Trace} (v : W.Open t f) (e g h x : Signal) :
    trim (prolong W.word.slots f e g h x) W.word.slots = f := by
  funext k
  unfold trim
  rw [prolong_le _ _ _ _ _ (min_le_right _ _)]
  rcases le_total k W.word.slots with le | le
  · rw [min_eq_left le]
  · rw [min_eq_right le,v.after le]

theorem Models.extend (m : W.Models (rest (rest s)) q) :
    W.extend.Models s (q.advance (rest s 0) (s 0)) := by
  constructor
  · exact fun f v => (decode_layer m v).1
  · intro a d e x good
    let r := rest s 0
    let t := s 0
    let b := q.oldB r t a d e x
    let c := q.oldC r t a d e x
    let g := Cycle.innerG r b c
    let h := Cycle.innerH r b c
    obtain ⟨old,vc,vp⟩ := (q.transfer r t a b c d e x g h).mpr
      ⟨good,rfl,rfl,rfl,rfl⟩
    obtain ⟨f,v,fa,fb,fc,fd⟩ := m.exists_trace _ _ _ _ old
    let w := prolong W.word.slots f e g h x
    have p0 : w 0 = a := (prolong_le _ _ _ _ _ (Nat.zero_le _)).trans fa
    have p1 : w W.hole = b := (prolong_le _ _ _ _ _ W.bound.le).trans fb
    have p2 : w (W.hole+1) = c := (prolong_le _ _ _ _ _ W.bound).trans fc
    have p3 : w W.word.slots = d := (prolong_le _ _ _ _ _ le_rfl).trans fd
    have p4 : w (W.word.slots+1) = e := by simp [w,prolong]
    have p5 : w (W.word.slots+2) = g := by simp [w,prolong]
    have p6 : w (W.word.slots+3) = h := by simp [w,prolong]
    have last (k : ℕ) (le : W.word.slots+4 ≤ k) : w k = x := by
      unfold w prolong
      split_ifs <;> first | omega | rfl
    refine ⟨w,(W.open_extend s w).mpr ?_,p0,p3,p4,last _ le_rfl⟩
    refine ⟨?_,?_,?_,fun k l => (last k l).trans (last _ le_rfl).symm⟩
    · unfold w; rw [trim_prolong v]; exact v
    · rw [p1,p2,p5,p6]; exact vc
    · rw [p4,p5,p6,last _ le_rfl]; exact vp
  · intro f g vf vg a d e x
    rw [extend_hole] at d e
    rw [extend_slots] at x
    obtain ⟨_,fb,fc,fi,fj⟩ := decode_layer m vf
    obtain ⟨_,gb,gc,gi,gj⟩ := decode_layer m vg
    have b : f W.hole = g W.hole := by rw [fb,gb,a,d,e,x]
    have c : f (W.hole+1) = g (W.hole+1) := by rw [fc,gc,a,d,e,x]
    have same := m.unique _ _ ((W.open_extend _ _).mp vf).1 ((W.open_extend _ _).mp vg).1
      (by simpa [trim] using a)
      (by simpa only [trim_le _ W.bound.le] using b)
      (by simpa only [trim_le _ W.bound] using c)
      (by simpa [trim] using d)
    funext k
    by_cases small : k ≤ W.word.slots
    · simpa only [trim_le _ small] using congrFun same k
    have : k = W.word.slots+1 ∨ k = W.word.slots+2 ∨
        k = W.word.slots+3 ∨ W.word.slots+4 ≤ k := by omega
    rcases this with rfl | rfl | rfl | l
    · exact e
    · rw [fi,gi,b,c]
    · rw [fj,gj,b,c]
    · exact (vf.after l).trans (x.trans (vg.after l).symm)

end MathResearch.Rigid.Gap
