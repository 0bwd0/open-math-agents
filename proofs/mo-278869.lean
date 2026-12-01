import OMAStatements.S_mo_278869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278869.main := by
  intro F K _ _ _ _ M₁ M₂ γ
  let g := γ.toAlgHom.liftNormal K
  refine ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), ?_⟩
  intro x
  exact γ.toAlgHom.liftNormal_commutes K x
