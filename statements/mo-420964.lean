import Mathlib

namespace OMA.S_mo_420964

/-- https://mathoverflow.net/questions/420964
In dimension two, the assertion that the volume element times a generator
is even needs a parity hypothesis: for the following graded complex
Clifford representation, c₁²=c₂²=−1, c₁c₂=−c₂c₁, and the volume element
c₁c₂ multiplied by c₁ equals c₂, which is nonzero and anticommutes with
the grading operator J. Thus it is odd in this representation. -/
theorem main :
    let c₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let c₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    c₁*c₁ = -1 ∧ c₂*c₂ = -1 ∧ c₁*c₂ = -(c₂*c₁) ∧
      c₁*c₂*c₁ = c₂ ∧ c₁*J = -(J*c₁) ∧ c₂*J = -(J*c₂) ∧ c₂ ≠ 0 := by
  sorry

end OMA.S_mo_420964