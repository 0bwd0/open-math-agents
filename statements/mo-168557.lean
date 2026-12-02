import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.ZMod.Basic

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_168557

abbrev MagneticIndex (n : ℕ) := ZMod (n + 1)

/-- Operator-norm defect in the finite-dimensional Weyl relation \(UV=\omega VU\). -/
noncomputable def weylDefect {n : ℕ} (ω : ℂ)
    (U V : Matrix.unitaryGroup (MagneticIndex n) ℂ) : ℝ :=
  ‖((U : Matrix (MagneticIndex n) (MagneticIndex n) ℂ) * V) -
    ω • ((V : Matrix (MagneticIndex n) (MagneticIndex n) ℂ) * U)‖

/--
In fixed dimension the optimal Weyl-relation defect is the distance to the nearest
root of unity of that dimension. The lower bound uses the determinant-one spectrum
of the multiplicative commutator, and clock and shift matrices attain every
root-of-unity distance. This gives a finite matrix result for the rotation algebra
in MathOverflow 168557.
-/
theorem main :
    (∀ (n : ℕ) (ω : ℂ), ‖ω‖ = 1 →
      ∀ U V : Matrix.unitaryGroup (MagneticIndex n) ℂ,
        ∃ z : ℂ, z ^ (n + 1) = 1 ∧ ‖z - ω‖ ≤ weylDefect ω U V) ∧
    (∀ (n : ℕ) (ω z : ℂ), z ^ (n + 1) = 1 →
      ∃ U V : Matrix.unitaryGroup (MagneticIndex n) ℂ, weylDefect ω U V = ‖z - ω‖) := by
  sorry

end OMA.S_mo_168557
