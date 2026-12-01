import Mathlib

namespace OMA.S_mo_459641

/-- https://mathoverflow.net/questions/459641
In a quotient of a function space by the subspace of constant functions,
two functions determine the same class exactly when their difference is
constant. This formalizes the algebraic quotient in the full space of
real-valued functions; it does not address Sobolev regularity or topology. -/
theorem main : ∀ (X : Type) (u v : X → ℝ),
    let C : Submodule ℝ (X → ℝ) := LinearMap.range
      ({ toFun := fun c _ => c, map_add' := by intros; ext; simp,
         map_smul' := by intros; ext; simp } : ℝ →ₗ[ℝ] (X → ℝ))
    (Submodule.Quotient.mk u : (X → ℝ) ⧸ C) = Submodule.Quotient.mk v ↔
      ∃ c : ℝ, ∀ x, u x - v x = c := by
  sorry

end OMA.S_mo_459641
