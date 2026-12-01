import Mathlib

/-! # Successive Schur complements compose
Source: https://mathoverflow.net/questions/158437
-/
namespace OMA.S_mo_158437

/-- Keep the original labels. Index the union pivot by the tagged union of
its two disjoint parts, and the answer by the complement of their union. -/
theorem main : ∀ (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k) (S T : Finset ι), Disjoint S T →
    let R := (S ∪ T)ᶜ
    let A := M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)
    let B := M.submatrix (Subtype.val : S → ι) (Subtype.val : R → ι)
    let C := M.submatrix (Subtype.val : S → ι) (Subtype.val : T → ι)
    let D := M.submatrix (Subtype.val : R → ι) (Subtype.val : S → ι)
    let E := M.submatrix (Subtype.val : R → ι) (Subtype.val : R → ι)
    let F := M.submatrix (Subtype.val : R → ι) (Subtype.val : T → ι)
    let G := M.submatrix (Subtype.val : T → ι) (Subtype.val : S → ι)
    let H := M.submatrix (Subtype.val : T → ι) (Subtype.val : R → ι)
    let I := M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)
    let K := I - G * A⁻¹ * C
    let P := Matrix.fromBlocks A C G I
    IsUnit A.det → IsUnit K.det → IsUnit P.det ∧
    E - D * A⁻¹ * B - (F - D * A⁻¹ * C) * K⁻¹ * (H - G * A⁻¹ * B) =
      E - Matrix.fromCols D F * P⁻¹ * Matrix.fromRows B H := by sorry
end OMA.S_mo_158437
