import MathResearch.Distance.Confluence
import MathResearch.Distance.Cardinality
import MathResearch.Distance.Distance

/-!
# The singleton repeat in the general model
-/

namespace MathResearch.Distance.Pattern

def repeatFamily : Family := fun p => p = [(0,false),(0,false)]

theorem active_repeat : Active repeatFamily := ⟨_,rfl,by simp⟩

theorem repeat_modulus : Modulus repeatFamily 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p hp x
    unfold repeatFamily at hp
    subst p
    by_cases hx : x = 0
    · subst x
      decide
    · simp [mult, names, Ne.symm hx]
  · intro d hd
    exact hd _ (show repeatFamily [(0,false),(0,false)] from rfl) 0

variable {α : Type} {u v : List α}

theorem drop_repeat : Drop repeatFamily u v ↔ Delete u v := by
  constructor
  · rintro ⟨p,hp,_,f,hf,h⟩
    unfold repeatFamily at hp
    subst p
    cases h with
    | slot _ l h =>
      cases h with
      | slot _ b h =>
        cases h with
        | done =>
          rename_i r
          exact ⟨l,f 0,b,r,hf 0,by simp [readBlock, List.append_assoc],
            by simp [List.append_assoc]⟩
  · rintro ⟨l,x,b,r,hx,rfl,rfl⟩
    refine ⟨_,rfl,by simp,fun _ => x,fun _ => hx,?_⟩
    simpa [List.append_assoc, readBlock] using
      Cut.slot (0,false) l (Cut.slot (0,false) b (Cut.done (f := fun _ => x) r))

variable [DecidableEq α]

theorem repeat_component :
    Reach repeatFamily u v ↔ ∃ n, Walk n u v := by
  rw [components repeat_modulus active_repeat, connected_iff]
  rfl

theorem repeat_confluent : Confluent repeatFamily α :=
  confluent_of_short repeat_modulus active_repeat (p := [(0,false),(0,false)]) rfl rfl

/-- On an infinite alphabet, the singleton repeat is confluent but has
    infinitely many connected components. -/
theorem infinite_repeat [Infinite α] :
    Confluent repeatFamily α ∧ Infinite (Classes repeatFamily α) :=
  ⟨repeat_confluent, infinite_classes repeat_modulus (by decide)⟩

end MathResearch.Distance.Pattern
