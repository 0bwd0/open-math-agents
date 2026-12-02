import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Homomorphism from a product of spin groups to a bigger spin group

Source: https://mathoverflow.net/questions/407036

For any field `F` in which `2` is invertible and any natural numbers `n` and `m`, we formalize the
natural group homomorphism `Spin(n) × Spin(m) →* Spin(n + m)` lifting the standard block-diagonal
embedding `SO(n) × SO(m) →* SO(n + m)`.

Here `Spin F k` is Mathlib's `spinGroup` for the standard negative-definite diagonal quadratic form
`Q_k(v) = -∑ i, (v i)²` on `Fin k → F` (matching Mathlib's Clifford conjugation convention where
`star (ι v) = -ι v`, so unit vectors satisfy `star (ι v) * ι v = 1`), and `SO F k` is
`Matrix.specialOrthogonalGroup (Fin k) F`. The natural homomorphism sends `(x, y)` to the product
of the orthogonal Clifford-algebra embeddings of `x` and `y` into `CliffordAlgebra (stdForm F (n + m))`,
which commute because elements of `spinGroup` lie in the even subalgebra.
-/

namespace OMA.S_mo_407036

/-- The standard diagonal quadratic form `v ↦ -∑ i, (v i)²` on `Fin k → F`, matching Mathlib's
Clifford conjugation convention `star (ι v) = -ι v` for `spinGroup`. -/
noncomputable def stdForm (F : Type*) [Field F] (k : ℕ) : QuadraticForm F (Fin k → F) :=
  QuadraticMap.weightedSumSquares F (fun _ : Fin k => (-1 : F))

/-- The spin group `Spin(k)` over `F` as Mathlib's `spinGroup` for `stdForm F k`. -/
abbrev Spin (F : Type*) [Field F] (k : ℕ) : Type _ :=
  spinGroup (stdForm F k)

/-- The special orthogonal group `SO(k)` over `F`. -/
abbrev SO (F : Type*) [Field F] (k : ℕ) : Type _ :=
  Matrix.specialOrthogonalGroup (Fin k) F

/-- A matrix `A ∈ SO(k)` represents the vector action of `x ∈ Spin(k)` when conjugation by `x` in
the Clifford algebra acts on vectors via `A`. -/
def Represents {F : Type*} [Field F] {k : ℕ} (x : Spin F k) (A : SO F k) : Prop :=
  ∀ v : Fin k → F,
    (x : CliffordAlgebra (stdForm F k)) * CliffordAlgebra.ι (stdForm F k) v *
        ((x⁻¹ : Spin F k) : CliffordAlgebra (stdForm F k)) =
      CliffordAlgebra.ι (stdForm F k) (A.1.mulVec v)

/-- The block-diagonal embedding of `n × n` and `m × m` matrices into `(n + m) × (n + m)`
matrices. -/
def blockDiagMatrix {F : Type*} [Field F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (n + m)) (Fin (n + m)) F :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/-- Left coordinate embedding `(Fin n → F) →ₗ[F] (Fin (n + m) → F)`. -/
def inlLinear (F : Type*) [Field F] (n m : ℕ) : (Fin n → F) →ₗ[F] (Fin (n + m) → F) where
  toFun v k := (finSumFinEquiv.symm k).elim v (fun _ => 0)
  map_add' v w := by
    ext k
    cases h : finSumFinEquiv.symm k <;> simp [h]
  map_smul' c v := by
    ext k
    cases h : finSumFinEquiv.symm k <;> simp [h]

/-- Right coordinate embedding `(Fin m → F) →ₗ[F] (Fin (n + m) → F)`. -/
def inrLinear (F : Type*) [Field F] (n m : ℕ) : (Fin m → F) →ₗ[F] (Fin (n + m) → F) where
  toFun w k := (finSumFinEquiv.symm k).elim (fun _ => 0) w
  map_add' v w := by
    ext k
    cases h : finSumFinEquiv.symm k <;> simp [h]
  map_smul' c v := by
    ext k
    cases h : finSumFinEquiv.symm k <;> simp [h]

/-- Left isometric embedding `stdForm F n →qᵢ stdForm F (n + m)`. -/
noncomputable def inlIsometry (F : Type*) [Field F] (n m : ℕ) :
    stdForm F n →qᵢ stdForm F (n + m) where
  toLinearMap := inlLinear F n m
  map_app' v := by
    simp only [stdForm, QuadraticMap.weightedSumSquares_apply, inlLinear]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun s => (-1 : F) • (s.elim v (fun _ => 0) *
      s.elim v (fun _ => 0))) (fun _ => rfl)]
    simp [Fintype.sum_sum_type]

/-- Right isometric embedding `stdForm F m →qᵢ stdForm F (n + m)`. -/
noncomputable def inrIsometry (F : Type*) [Field F] (n m : ℕ) :
    stdForm F m →qᵢ stdForm F (n + m) where
  toLinearMap := inrLinear F n m
  map_app' w := by
    simp only [stdForm, QuadraticMap.weightedSumSquares_apply, inrLinear]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun s => (-1 : F) • (s.elim (fun _ => 0) w *
      s.elim (fun _ => 0) w)) (fun _ => rfl)]
    simp [Fintype.sum_sum_type]

/-- Over any field `F` with `2` invertible and any `n, m : ℕ`, the canonical vector
representations `π₁ : Spin(n) →* SO(n)`, `π₂ : Spin(m) →* SO(m)`, and
`π₁₂ : Spin(n + m) →* SO(n + m)` exist, and there is a natural group homomorphism
`φ : Spin(n) × Spin(m) →* Spin(n + m)` given by the product of the left and right Clifford-algebra
embeddings that lifts the block-diagonal homomorphism `SO(n) × SO(m) →* SO(n + m)`. -/
theorem main :
    ∀ (F : Type*) [Field F] [Invertible (2 : F)] (n m : ℕ),
      ∃ (π₁ : Spin F n →* SO F n) (π₂ : Spin F m →* SO F m)
        (π₁₂ : Spin F (n + m) →* SO F (n + m))
        (φ : Spin F n × Spin F m →* Spin F (n + m)),
        (∀ x, Represents x (π₁ x)) ∧
        (∀ y, Represents y (π₂ y)) ∧
        (∀ z, Represents z (π₁₂ z)) ∧
        (∀ x y, (π₁₂ (φ (x, y))).1 = blockDiagMatrix (π₁ x).1 (π₂ y).1) ∧
        (∀ x y, (φ (x, y) : CliffordAlgebra (stdForm F (n + m))) =
          CliffordAlgebra.map (inlIsometry F n m) (x : CliffordAlgebra (stdForm F n)) *
          CliffordAlgebra.map (inrIsometry F n m) (y : CliffordAlgebra (stdForm F m))) := by
  sorry

end OMA.S_mo_407036
