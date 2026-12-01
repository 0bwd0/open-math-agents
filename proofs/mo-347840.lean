import OMAStatements.S_mo_347840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  intro A B X _ _ _ _ _ _ _ _ f hs
  obtain ⟨s, hs⟩ := hs
  have h : Function.LeftInverse (fun k : C(A, X) => k.comp s) (fun g : C(B, X) => g.comp f) := by
    intro g
    ext b
    exact congrArg g (hs b)
  exact (h.isClosedEmbedding s.continuous_precomp f.continuous_precomp).isProperMap
