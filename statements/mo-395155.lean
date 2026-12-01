import Mathlib

namespace OMA.S_mo_395155

/-- Source: https://mathoverflow.net/questions/395155
For n=1, every pair of complex matrices commutes and the whole matrix space
has dimension 1. Thus every 1×1 matrix has the full one-dimensional
centralizer and is regular, so C₁⁰=C₁. Affineness and scheme-theoretic
language are not formalized. -/
theorem main :
    (∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, X*Y = Y*X) ∧
    Module.finrank ℂ (Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  sorry

end OMA.S_mo_395155