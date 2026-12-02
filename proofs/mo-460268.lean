import OMAStatements.S_mo_460268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g φ D
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [commutatorElement_def, ← map_inv (SemidirectProduct.inr (φ := φ)), ← SemidirectProduct.inl_aut, ← map_inv, ← map_mul]
    congr 1
    rw [ofAdd_sub, div_eq_mul_inv]
    rfl
  · have : Set.range (fun v : V => ρ g v - v) = (D.range : Set V) := by
      ext x; simp [D]
    rw [this, Submodule.span_eq]
  · intro v
    rw [Submodule.Quotient.eq]
    exact ⟨v, by simp [D]⟩

