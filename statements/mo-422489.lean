import Mathlib
open scoped Matrix

namespace OMA.S_mo_422489

/-- For two indices, the permutation Gram matrix occurring in unitary
Weingarten calculus has the displayed inverse. In particular, its identity
entry is `1/(d²-1)`, the singleton subgroup sum for `k=2` in MathOverflow
422489. The identification of this inverse with the Haar integral is not
formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (d : ℝ) (hd : 2 ≤ d),
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![d^2, d; d, d^2]
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1/(d^2-1), -1/(d*(d^2-1)); -1/(d*(d^2-1)), 1/(d^2-1)]
    G * W = 1 ∧ W * G = 1 := by
  sorry

end OMA.S_mo_422489
