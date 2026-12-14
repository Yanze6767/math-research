import MathResearch.Skolem.Words

/-!
# From arrangements to words, without dividing by a factorial
-/

namespace MathResearch.Skolem

open Finset

noncomputable section
variable {n : ℕ} {D : Finset ℤ} {d : Index n}

def shape (d : Index n) := univ.image d

theorem shape_mem (d : Index n) (i : Fin n) : d i ∈ shape d :=
  mem_image_of_mem _ (mem_univ i)

theorem distinct (h : shape d ∈ sets n) : Function.Injective d := by
  have e := ((mem_sets _).mp h).2
  have eq : (univ.image d).card = (univ : Finset (Fin n)).card := by simpa using e
  exact fun i j u => (card_image_iff.mp eq) (mem_univ i) (mem_univ j) u

def decode (σ : Arrange n) : Word n := fun k =>
  let i := slot (σ.symm k)
  ⟨(σ (right i)).val - (σ (left i)).val,by omega⟩

theorem read_decode (h : shape d ∈ sets n) {σ : Arrange n} (e : dist σ = d) (k : Pos n) :
    atPos (decode σ) (σ k) = d (slot k) := by
  have a := ((mem_sets _).mp h).1 _ (shape_mem d (slot k))
  have u := congrFun e (slot k)
  unfold dist at u
  simp only [atPos,decode,Equiv.symm_apply_apply]
  omega

theorem pair_decode (h : shape d ∈ sets n) {σ : Arrange n} (e : dist σ = d) (i : Fin n) :
    occurs (decode σ) (d i) (σ (left i)) (σ (right i)) := by
  have u := ((mem_sets _).mp h).1 _ (shape_mem d i)
  have v := congrFun e i
  unfold dist at v
  refine ⟨by rw [Fin.lt_def];omega,v,?_⟩
  intro k
  obtain ⟨k,rfl⟩ := σ.surjective k
  rw [read_decode h e, (distinct h).eq_iff, σ.injective.eq_iff,σ.injective.eq_iff]
  constructor
  · cases k using pos_cases with
    | hl j => rw [slot_left]; rintro rfl; exact Or.inl rfl
    | hr j => rw [slot_right]; rintro rfl; exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp

theorem decode_mem (h : shape d ∈ sets n) {σ : Arrange n} (e : dist σ = d) :
    decode σ ∈ bucket n (shape d) := by
  have eq : letters (decode σ) = shape d := by
    ext x
    simp only [letters,shape,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨u,rfl⟩ := σ.surjective k
      exact ⟨slot u,(read_decode h e u).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ (left i),by rw [read_decode h e,slot_left]⟩
  rw [mem_bucket]
  refine ⟨?_,eq⟩
  intro x hx
  rw [eq] at hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,_,pair_decode h e i⟩

theorem decode_inj (h : shape d ∈ sets n) {σ τ : Arrange n}
    (e : dist σ = d) (f : dist τ = d) (eq : decode σ = decode τ) : σ = τ := by
  have u (i : Fin n) : σ (left i) = τ (left i) ∧ σ (right i) = τ (right i) :=
    occurs_unique (pair_decode h e i) (by rw [eq]; exact pair_decode h f i)
  exact Equiv.ext (pos_cases (fun i => (u i).1) (fun i => (u i).2))

def fromPairs (a b : Fin n → Pos n) (k : Pos n) :=
  if ((blockEquiv n).symm k).2 then a (slot k) else b (slot k)

@[simp] theorem from_left (a b : Fin n → Pos n) (i : Fin n) :
    fromPairs a b (left i) = a i := by
  rw [← block_left]
  simp only [fromPairs,slot,Equiv.symm_apply_apply,if_true]
@[simp] theorem from_right (a b : Fin n → Pos n) (i : Fin n) :
    fromPairs a b (right i) = b i := by
  rw [← block_right]
  simp only [fromPairs,slot,Equiv.symm_apply_apply]
  rfl

theorem decode_surj (h : shape d ∈ sets n) {w : Word n} (hw : w ∈ bucket n (shape d)) :
    ∃ σ : Arrange n, dist σ = d ∧ decode σ = w := by
  obtain ⟨good,eq⟩ := (mem_bucket _ _).mp hw
  have per (i : Fin n) := good (d i) (eq.symm ▸ shape_mem d i)
  choose a b hab using per
  have onto : Function.Surjective (fromPairs a b) := by
    intro k
    have t := letter_mem w k
    rw [eq] at t
    obtain ⟨i,_,hi⟩ := mem_image.mp t
    rcases ((hab i).2.2 k).mp hi.symm with e | e
    · exact ⟨left i,by rw [from_left,e]⟩
    · exact ⟨right i,by rw [from_right,e]⟩
  let σ : Arrange n := Equiv.ofBijective (fromPairs a b)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,rfl⟩)
  have l (i : Fin n) : σ (left i) = a i := from_left _ _ _
  have r (i : Fin n) : σ (right i) = b i := from_right _ _ _
  have e : dist σ = d := by
    funext i
    rw [dist,l,r]
    exact (hab i).2.1
  refine ⟨σ,e,?_⟩
  funext k
  obtain ⟨k,rfl⟩ := σ.surjective k
  suffices v : atPos (decode σ) (σ k) = atPos w (σ k) from
    Fin.ext (Nat.cast_injective v)
  rw [read_decode h e]
  cases k using pos_cases with
  | hl i =>
    rw [slot_left,l]
    exact ((hab i).2.2 _).mpr (Or.inl rfl) |>.symm
  | hr i =>
    rw [slot_right,r]
    exact ((hab i).2.2 _).mpr (Or.inr rfl) |>.symm

theorem bucket_eq (h : shape d ∈ sets n) :
    (bucket n (shape d)).card = (arrangements d).card := by
  symm
  refine card_bij (fun σ _ => decode σ)
    (fun σ hσ => decode_mem h ((mem_arrangements _ _).mp hσ))
    (fun σ hσ τ hτ => decode_inj h ((mem_arrangements _ _).mp hσ) ((mem_arrangements _ _).mp hτ)) ?_
  intro w hw
  obtain ⟨σ,e,rfl⟩ := decode_surj h hw
  exact ⟨σ,(mem_arrangements _ _).mpr e,rfl⟩

end
end MathResearch.Skolem
