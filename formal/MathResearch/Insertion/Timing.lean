import MathResearch.Schedule
import MathResearch.Restrictions

/-!
# A two-letter and three-letter test for simultaneous reduction schedules
-/

namespace MathResearch.Nesting.Word

open Finset
variable {n b k : ℕ} {w : Word n} {X Y : Finset (Fin n)}
  {t : Fin n → ℕ} {x y z : Fin n}

/-- Given x → y and x → z, the four remaining arrows in the triple are
    y → x, z → x, y → z, z → y. Either all three letters cross, or
    both y and z are inside x and exactly one contains the other. -/
def Allowed (a b c d : Prop) : Prop :=
  (a ∧ b ∧ c ∧ d) ∨ (¬a ∧ ¬b ∧ ((c ∧ ¬d) ∨ (d ∧ ¬c)))

theorem Allowed.flip {a b c d : Prop} (h : Allowed a b c d) : Allowed b a d c := by
  unfold Allowed at *
  tauto

/-- Round numbers decrease with time. The first round has number b-1.
    The letters outside X are deleted singly before any rounds. -/
structure Timing (w : Word n) (X : Finset (Fin n)) (b : ℕ) (t : Fin n → ℕ) : Prop where
  bound : ∀ x ∈ X, t x < b
  order : ∀ x ∈ X, ∀ y ∈ X, w.Hits x y → t x ≤ t y
  triple : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, y ≠ z →
    w.Hits x y → w.Hits x z → t x = t y → t x = t z →
    Allowed (w.Hits y x) (w.Hits z x) (w.Hits y z) (w.Hits z y)

theorem contains_of_one_way (h : w.Hits x y) (k : ¬w.Hits y x) : w.Contains x y := by
  have hx := w.ordered x
  have hy := w.ordered y
  have hne := w.hits_ne h
  have hl : w.l x ≠ w.l y := fun e => hne (w.left_unique _ _ e)
  have hr : w.r x ≠ w.r y := fun e => hne (w.right_unique _ _ e)
  unfold Hits at h k
  unfold Contains
  omega

theorem contains_one_way (h : w.Contains x y) : w.Hits x y ∧ ¬w.Hits y x := by
  have := w.ordered y
  unfold Hits
  unfold Contains at h
  omega

theorem Schedule.timing (h : w.Schedule X b t) : w.Timing X b t := by
  refine ⟨h.bound, h.order, ?_⟩
  intro x hx y hy z hz hne xy xz e f
  have hn := h.conflict hx hy hz e f
  by_contra bad
  apply hn
  refine ⟨xy,xz,hne,?_⟩
  rintro (⟨c₁,c₂,c₃⟩ | ⟨d₁,d₂,d₃ | d₃⟩)
  · exact bad (.inl ⟨c₁.2,c₂.2,c₃.1,c₃.2⟩)
  · exact bad (.inr ⟨(contains_one_way d₁).2,(contains_one_way d₂).2,
      .inl (contains_one_way d₃)⟩)
  · exact bad (.inr ⟨(contains_one_way d₁).2,(contains_one_way d₂).2,
      .inr (contains_one_way d₃)⟩)

theorem Timing.shrink (h : w.Timing X b t) (sub : Y ⊆ X)
    (lt : ∀ y ∈ Y, t y < k) : w.Timing Y k t :=
  ⟨lt, fun x hx y hy => h.order x (sub hx) y (sub hy),
    fun x hx y hy z hz => h.triple x (sub hx) y (sub hy) z (sub hz)⟩

/-- The candidate block at x contains its live out-neighbors. -/
def cone (w : Word n) (X : Finset (Fin n)) (x : Fin n) :=
  insert x (X.filter (w.Hits x))

theorem mem_cone : y ∈ w.cone X x ↔ y = x ∨ (y ∈ X ∧ w.Hits x y) := by
  simp [cone]

theorem Timing.top (h : w.Timing X (b+1) t) (hx : x ∈ X) (hxt : t x = b)
    (hy : y ∈ X) (xy : w.Hits x y) : t y = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ (h.bound _ hy)) (hxt ▸ h.order _ hx _ hy xy)

theorem Timing.uniform (h : w.Timing X (b+1) t) (hx : x ∈ X) (hxt : t x = b) :
    w.Uniform (w.cone X x) := by
  have top := fun y hy xy => h.top hx hxt (y := y) hy xy
  have triple : ∀ y ∈ X, w.Hits x y → ∀ z ∈ X, w.Hits x z → y ≠ z →
      Allowed (w.Hits y x) (w.Hits z x) (w.Hits y z) (w.Hits z y) := by
    intro y hy xy z hz xz hne
    exact h.triple x hx y hy z hz hne xy xz (hxt.trans (top y hy xy).symm)
      (hxt.trans (top z hz xz).symm)
  by_cases hc : ∃ y ∈ X, w.Hits x y ∧ w.Hits y x
  · obtain ⟨a,ha,xa,ax⟩ := hc
    have back : ∀ y ∈ X, w.Hits x y → w.Hits y x := by
      intro y hy xy
      by_cases e : y = a
      · exact e.symm ▸ ax
      exact ((triple y hy xy a ha xa e).resolve_right (fun k => k.2.1 ax)).1
    left
    intro y hyc z hzc ne
    rcases mem_cone.mp hyc with rfl | ⟨hy,xy⟩ <;>
      rcases mem_cone.mp hzc with rfl | ⟨hz,xz⟩
    · contradiction
    · exact ⟨xz,back z hz xz⟩
    · exact ⟨back y hy xy,xy⟩
    · exact ((triple y hy xy z hz xz ne).resolve_right
        (fun k => k.1 (back y hy xy))).2.2
  · have one : ∀ y ∈ X, w.Hits x y → ¬w.Hits y x :=
      fun y hy xy yx => hc ⟨y,hy,xy,yx⟩
    right
    intro y hyc z hzc ne
    rcases mem_cone.mp hyc with rfl | ⟨hy,xy⟩ <;>
      rcases mem_cone.mp hzc with rfl | ⟨hz,xz⟩
    · contradiction
    · exact .inl (contains_of_one_way xz (one z hz xz))
    · exact .inr (contains_of_one_way xy (one y hy xy))
    · rcases ((triple y hy xy z hz xz ne).resolve_left
        (fun k => one y hy xy k.1)).2.2 with yz | zy
      · exact .inl (contains_of_one_way yz.1 yz.2)
      · exact .inr (contains_of_one_way zy.1 zy.2)

/-- No other live endpoint can penetrate this block. -/
theorem Timing.block (h : w.Timing X (b+1) t) (hx : x ∈ X) (hxt : t x = b) :
    w.Block X (w.cone X x) := by
  refine ⟨⟨x,mem_cone.mpr (.inl rfl)⟩, ?_, h.uniform hx hxt, ?_⟩
  · intro y hy
    rcases mem_cone.mp hy with rfl | ⟨hy',_⟩
    · exact hx
    · exact hy'
  · intro y hyc z hz yz
    apply mem_cone.mpr
    rcases mem_cone.mp hyc with hxy | ⟨hy,xy⟩
    · subst y
      exact .inr ⟨hz,yz⟩
    by_cases e : z = x
    · exact .inl e
    right
    refine ⟨hz,?_⟩
    by_cases yx : w.Hits y x
    · have ty := h.top hx hxt hy xy
      have tz := h.top hy ty hz yz
      have allowed := h.triple y hy x hx z hz (Ne.symm e) yx yz
        (ty.trans hxt.symm) (ty.trans tz.symm)
      exact (allowed.resolve_right (fun k => k.1 xy)).2.2.1
    · have d := contains_of_one_way xy yx
      unfold Contains at d
      unfold Hits at yz ⊢
      omega

/-- Perform the full maximal round. It can only delete extra letters,
    so the restriction of the remaining timing is still valid. -/
theorem Timing.reduce (h : w.Timing X b t) : w.Reduces X b := by
  classical
  induction b generalizing X with
  | zero =>
    have he : X = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => (Nat.not_lt_zero _) (h.bound _ hx))
    subst X
    exact .empty
  | succ b ih =>
    let R := univ.filter fun x => ∃ U, w.Block X U ∧ x ∈ U
    have hr : w.Round X R := by intro x; simp [R]
    apply Reduces.round hr
    apply ih
    apply h.shrink sdiff_subset
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    have ht := h.bound x h₁
    by_contra! hn
    exact h₂ ((hr x).mpr ⟨_,h.block h₁ (by omega),mem_cone.mpr (.inl rfl)⟩)

theorem Timing.cost (h : w.Timing X b t) : w.Reduces univ (n - X.card + b) := by
  simpa using w.pad h.reduce (subset_univ X)

theorem HasIndex.lower (h : w.HasIndex k) (ht : w.Timing X b t) :
    k + X.card ≤ n + b := by
  have le : X.card ≤ n := by simpa using card_le_univ X
  have := h.2 _ ht.cost
  omega

def Optimal (w : Word n) (k : ℕ) (X : Finset (Fin n)) (b : ℕ) (t : Fin n → ℕ) :=
  w.Timing X b t ∧ k + X.card = n + b

theorem HasIndex.optimal (h : w.HasIndex k) : ∃ X b t, w.Optimal k X b t := by
  obtain ⟨X,b,t,_,hs,hcost⟩ := h.1.schedule
  exact ⟨X,b,t,hs.timing,by simpa using hcost⟩

theorem index_formula (w : Word n) (k : ℕ) :
    w.HasIndex k ↔ (∃ X b t, w.Optimal k X b t) ∧
      ∀ X b t, w.Timing X b t → k + X.card ≤ n + b := by
  constructor
  · exact fun h => ⟨h.optimal,fun _ _ _ => h.lower⟩
  · rintro ⟨⟨X,b,t,ht,he⟩,lower⟩
    obtain ⟨j,hj⟩ := w.has_index
    obtain ⟨Y,c,s,hs,hf⟩ := hj.optimal
    have h₁ := hj.lower ht
    have h₂ := lower _ _ _ hs
    have eq : k = j := by omega
    exact eq.symm ▸ hj

end MathResearch.Nesting.Word
