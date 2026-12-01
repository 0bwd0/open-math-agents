import Mathlib

/-!
Source: https://mathoverflow.net/questions/318747
Formalization: AI-generated with Codex, submitted by @Genbox.

The unit sphere in R^n contains at least 2n integer lattice points: the
positive and negative coordinate vectors. In particular, such counts cannot
be bounded independently of ambient dimension when the sphere dimension
is allowed to vary with it.
-/

namespace OMA.S_mo_318747

theorem main : ∀ n : ℕ, ∃ f : Fin n × Bool → Fin n → ℤ,
    Function.Injective f ∧ ∀ p, ∑ j, (f p j)^2 = 1 := by
  sorry

end OMA.S_mo_318747