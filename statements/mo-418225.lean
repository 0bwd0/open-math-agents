import Mathlib

/-!
Source: https://mathoverflow.net/questions/418225
Formalization: AI-generated with Codex, submitted by @Genbox.

In the compact group SO(3), take the identity involution. The displayed
nonzero skew matrix A and its negative are distinct and conjugate by the
rotation R. Both have decomposition (β₀,β₁) = (A,0), respectively (-A,0),
with commuting components, disproving uniqueness of the pair as written.
The matrix identities are formalized; adjoint orbits and the Lie group
itself are not constructed.
-/
namespace OMA.S_mo_418225

theorem main :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0,-1,0; 1,0,0; 0,0,0]
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1,-1,-1]
    A.transpose = -A ∧ R.transpose * R = 1 ∧ R.det = 1 ∧
    R * A * R.transpose = -A ∧ A ≠ -A := by
  sorry

end OMA.S_mo_418225