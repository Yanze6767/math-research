import MathResearch.XRay.Unbounded

/-!
# A checked search for a second permutation with prescribed antidiagonal sums
-/

namespace MathResearch.XRay.Small

open Finset

variable {n : ℕ}

abbrev Entry (n : ℕ) := Fin n × Fin n

def diag (z : Entry n) := z.1.val + z.2.val
def index (q : Fin n → Fin n) (i : Fin n) := i.val + (q i).val

/-- An assignment of all unused columns with a given multiset of sums.
The Boolean records whether the new assignment differs from the old one. -/
def alternative : List (Entry n) → List (Fin n) → List ℕ → Bool → Bool
  | [], c, d, changed => changed && c.isEmpty && d.isEmpty
  | (i,j)::L, c, d, changed =>
    c.any fun k =>
      let s := i.val + k.val
      d.contains s && alternative L (c.erase k) (d.erase s) (changed || k != j)

theorem alternative_sound {L : List (Entry n)} {c : List (Fin n)} {d : List ℕ} {b : Bool}
    (rows : (L.map Prod.fst).Nodup) (ok : alternative L c d b = true) :
    ∃ q : Fin n → Fin n,
      ((L.map Prod.fst).map q).Perm c ∧
      ((L.map Prod.fst).map (index q)).Perm d ∧
      (b = true ∨ ∃ z ∈ L, q z.1 ≠ z.2) := by
  induction L generalizing c d b with
  | nil =>
    simp only [alternative,Bool.and_eq_true,List.isEmpty_iff] at ok
    exact ⟨id,by simp [ok.1.2],by simp [ok.2],Or.inl ok.1.1⟩
  | cons z L ih =>
    obtain ⟨i,j⟩ := z
    simp only [alternative,List.any_eq_true,Bool.and_eq_true,List.contains_iff] at ok
    obtain ⟨k,hk,hs,ha⟩ := ok
    simp only [List.map_cons,List.nodup_cons] at rows
    obtain ⟨q,hc,hd,he⟩ := ih rows.2 ha
    let u : Fin n → Fin n := fun t => if t = i then k else q t
    have eq (t) (ht : t ∈ L.map Prod.fst) : u t = q t :=
      if_neg (by rintro rfl;exact rows.1 ht)
    have src : u i = k := if_pos rfl
    refine ⟨u,?_,?_,?_⟩
    · rw [List.map_cons,List.map_cons,src,List.map_congr_left eq]
      exact (hc.cons k).trans (List.perm_cons_erase hk).symm
    · have same (t) (ht : t ∈ L.map Prod.fst) : index u t = index q t :=
        by rw [index,index,eq _ ht]
      rw [List.map_cons,List.map_cons,List.map_congr_left same,index,src]
      exact (hd.cons _).trans (List.perm_cons_erase hs).symm
    · rcases he with a|⟨z,hz,ne⟩
      · simp only [Bool.or_eq_true,bne_iff_ne] at a
        exact a.imp_right (fun ne => ⟨(i,j),List.mem_cons_self,src ▸ ne⟩)
      · refine Or.inr ⟨z,List.mem_cons_of_mem _ hz,?_⟩
        rw [eq _ (List.mem_map_of_mem hz)]
        exact ne

theorem ray_row (p : Perm n) (s : ℕ) :
    xray p s = (((List.finRange n).map (index p)).filter (fun t => t == s)).length := by
  rw [List.filter_map,List.length_map,← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter _),List.toFinset_filter,List.toFinset_finRange]
  simp [index,xray,line]

theorem second {p : Perm n} {L : List (Entry n)}
    (rows : (L.map Prod.fst).Perm (List.finRange n))
    (agree : ∀ z ∈ L, p z.1 = z.2)
    (ok : alternative L (List.finRange n) (L.map diag) false = true) :
    degeneracy p ≠ 1 := by
  obtain ⟨q,col,ds,ne⟩ := alternative_sound (rows.symm.nodup (List.nodup_finRange _)) ok
  have onto : Function.Surjective q := by
    intro j
    obtain ⟨i,_,hi⟩ := List.mem_map.mp (col.mem_iff.mpr (List.mem_finRange j))
    exact ⟨i,hi⟩
  let r := Equiv.ofBijective q ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,rfl⟩)
  have same : xray r = xray p := by
    have old : L.map diag = (L.map Prod.fst).map (index p) := by
      rw [List.map_map]
      exact List.map_congr_left (fun z hz => by
        simp only [Function.comp_apply,index,diag,agree z hz])
    rw [old] at ds
    have u := ((rows.symm.map (index q)).trans ds).trans (rows.map (index p))
    funext s
    rw [ray_row,ray_row]
    exact (u.filter _).length_eq
  intro one
  have f := (deg_one_iff p).mp one r same
  obtain ⟨z,hz,hn⟩ := ne.resolve_left (by decide)
  exact hn ((congrArg (fun g : Perm n => g z.1) f).trans (agree z hz))

end MathResearch.XRay.Small
