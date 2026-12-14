import MathResearch.Langford.Track

/-!
# Filling both parity tracks, with one prescribed omission
-/

namespace MathResearch.Langford

open Near

abbrev Steps := List (ℕ × ℕ)

structure Plan where
  widths : List Lin
  below : Steps
  above : Steps
  other : Steps
  deriving Repr

def follow (ops : Steps) (d e : Lin) (ss : List Slot) : Option (List Slot) :=
  match run ops d ss with
  | none => none
  | some (x,rs) => if x = e then some rs else none

def tracks (p : Plan) (a r b c d : Lin) : Bool :=
  match follow p.below a r (layout (Lin.num 0) p.widths) with
  | none => false
  | some xs =>
    match follow p.above (r.add (Lin.num 2)) b xs with
    | none => false
    | some ys =>
      match follow p.other c d ys with
      | some [] => true
      | _ => false

namespace Family

def lower (f : Family) := f.a.add (Lin.num (f.r.c%2))
def skip (f : Family) := f.a.add f.r
def upper (f : Family) :=
  (f.a.add f.n).add (Lin.num (if f.n.c%2 = f.r.c%2 then 2 else 1))
def first (f : Family) := f.a.add (Lin.num (1-f.r.c%2))
def last (f : Family) :=
  (f.a.add f.n).add (Lin.num (if f.n.c%2 = f.r.c%2 then 1 else 2))

def accepts (f : Family) (p : Plan) : Bool :=
  f.r.constantParity && f.n.constantParity &&
  decide (finish (Lin.num 0) p.widths = f.n.double) &&
  tracks p f.lower f.skip f.upper f.first f.last

end Family

variable {i j k : ℕ} {ss rs : List Slot} {P : Set ℤ} {a r b c d : Lin}
  {f : Family} {p : Plan}

theorem follow_sound {ops : Steps} (he : follow ops a b ss = some rs)
    (h : Free i j k P ss) :
    Leftover i j k P rs (progression (a.atN i j k) (b.atN i j k)) := by
  unfold follow at he
  split at he
  · contradiction
  · rename_i x ls hrun
    split at he
    · rename_i hn
      cases he
      subst x
      exact track hrun h
    · contradiction

theorem tracks_sound (he : tracks p a r b c d = true)
    (h : Free i j k P (layout (Lin.num 0) p.widths)) :
    Pack P ((progression (a.atN i j k) (r.atN i j k) ∪
      progression (r.atN i j k+2) (b.atN i j k)) ∪
      progression (c.atN i j k) (d.atN i j k)) := by
  unfold tracks at he
  split at he
  · contradiction
  rename_i xs hx
  obtain ⟨Q,sq,hq,lo⟩ := follow_sound hx h
  split at he
  · contradiction
  rename_i ys hy
  obtain ⟨R,sr,hr,hi⟩ := follow_sound hy hq
  simp only [Lin.at_add,Lin.at_num,Nat.cast_ofNat] at hi
  split at he
  · rename_i hz
    obtain ⟨T,_,_,other⟩ := follow_sound hz hr
    have both := lo.join hi (fun _ l m => l.2 m.1)
    have all := both.join other (by
      rintro z (a|a) h
      · exact a.2 (sr h.1)
      · exact a.2 h.1)
    apply all.mono _ Set.Subset.rfl
    rintro _ ((a|a)|a)
    · exact a.1
    · exact sq a.1
    · exact sq (sr a.1)
  · contradiction

theorem distances (hn : f.n.constantParity = true) (hr : f.r.constantParity = true)
    {A N R : ℕ} (ea : f.a.atN i j k = A) (en : f.n.atN i j k = N)
    (er : f.r.atN i j k = R) :
    {d | (A:ℤ) ≤ d ∧ d ≤ (A:ℤ)+N ∧ d ≠ (A:ℤ)+R} ⊆
      (progression (f.lower.atN i j k) (f.skip.atN i j k) ∪
      progression (f.skip.atN i j k+2) (f.upper.atN i j k)) ∪
      progression (f.first.atN i j k) (f.last.atN i j k) := by
  have h := Lin.fixed i j k hr
  have m := Lin.fixed i j k hn
  rw [er] at h
  rw [en] at m
  rintro x ⟨hx,hy,hz⟩
  simp only [Family.lower,Family.skip,Family.upper,Family.first,Family.last,
    Lin.at_add,Lin.at_num,ea,en,er,progression,Set.mem_union,Set.mem_setOf_eq]
  split <;> omega

theorem accepted (h : f.accepts p = true) : f.works := by
  simp only [Family.accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr,hn⟩,size⟩,cert⟩ := h
  intro i j k a n r ea en er
  have slots := (layout_ok i j k (Lin.num 0) p.widths).2
  rw [size,Lin.at_num,Nat.cast_zero,Lin.at_double,en] at slots
  exact (tracks_sound cert slots).mono Set.Subset.rfl (distances hn hr ea en er)

end MathResearch.Langford
