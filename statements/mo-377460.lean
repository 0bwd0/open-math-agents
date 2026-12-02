import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A continuous, nonadditive quasi-state on two-by-two matrices

Source: https://mathoverflow.net/questions/377460

The question asks whether a positive, complex-homogeneous functional that is additive
on commuting operators must be linear. The functional below agrees with normalized trace on
every normal matrix and is bounded by the largest diagonal entry in absolute value,
even though it fails additivity on an explicit pair.
-/

namespace OMA.S_mo_377460

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The algebra of complex two-by-two matrices. -/
abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The mean of the two diagonal entries. -/
noncomputable def diagonalMean (A : QubitMatrix) : ℂ :=
  (A 0 0 + A 1 1) / 2

/-- The first diagonal entry of the traceless part. -/
noncomputable def diagonalDifference (A : QubitMatrix) : ℂ :=
  (A 0 0 - A 1 1) / 2

/-- The sum of the squared norms of the three traceless coordinates. -/
def squaredRadius (d b c : ℂ) : ℝ :=
  Complex.normSq d + Complex.normSq b + Complex.normSq c

/-- The relative squared imbalance of the two off-diagonal entries, set to zero at the origin. -/
noncomputable def imbalance (d b c : ℂ) : ℝ :=
  (Complex.normSq b - Complex.normSq c) ^ 2 / squaredRadius d b c ^ 2

/-- The part of the functional which vanishes on normal matrices. -/
noncomputable def correction (d b c : ℂ) : ℂ :=
  d * (imbalance d b c : ℂ)

/-- The normalized trace plus a correction depending on the traceless part. -/
noncomputable def quasiState (A : QubitMatrix) : ℂ :=
  diagonalMean A + correction (diagonalDifference A) (A 0 1) (A 1 0)

/-- The diagonal matrix with entries 1 and -1. -/
def Z : QubitMatrix :=
  fun i j => if i = j then if i = 0 then 1 else -1 else 0

/-- The matrix unit with a single 1 in the upper-right corner. -/
def N : QubitMatrix :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

open Matrix in
/-- Positivity, homogeneity, commutative additivity and continuity do not force linearity. -/
theorem main :
    quasiState 1 = 1 ∧
    (∀ (k : ℂ) (A : QubitMatrix), quasiState (k • A) = k * quasiState A) ∧
    (∀ A B : QubitMatrix, A * B = B * A →
      quasiState (A + B) = quasiState A + quasiState B) ∧
    (∀ A : QubitMatrix, A * Aᴴ = Aᴴ * A → quasiState A = A.trace / 2) ∧
    (∀ A : QubitMatrix, A.PosSemidef → 0 ≤ quasiState A) ∧
    Continuous quasiState ∧
    (∀ A : QubitMatrix, ‖quasiState A‖ ≤ max ‖A 0 0‖ ‖A 1 1‖) ∧
    (∀ A : QubitMatrix, ‖quasiState A‖ ≤ ‖A‖) ∧
    quasiState Z = 0 ∧ quasiState N = 0 ∧ quasiState (Z + N) = 1 / 4 := by
  sorry

end OMA.S_mo_377460
