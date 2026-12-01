import Mathlib

/-!
# Is it possible to write down the explicit expressions of some extensions of conformal vector fields on spheres?
[Source](https://mathoverflow.net/questions/230618)

For each coordinate function `x ↦ x i` on the standard unit sphere `S^n ⊂ ℝ^{n+1}`,
its spherical gradient is `X_i(x) = e_i - x_i x`. The explicit vector field
`Y_i(x) = ((1 + ‖x‖^2) / 2) • e_i - x_i • x` is smooth on `ℝ^{n+1}`, conformal on
the unit ball `B_1(0)` (in fact on all of `ℝ^{n+1}`, with conformal factor `-x_i`),
and restricts to `X_i` on `S^n`.
-/

namespace OMA.S_mo_230618

open scoped RealInnerProductSpace

/-- The spherical gradient `∇_{g_{S^n}} x^i` of the `i`-th coordinate function on `S^n ⊂ ℝ^{n+1}`:
the orthogonal projection of the `i`-th standard basis vector onto `T_x S^n`. -/
noncomputable def sphericalGradCoord {n : ℕ} (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single i 1 - (x i) • x

/-- Explicit conformal extension `Y_i(x) = ((1 + ‖x‖^2) / 2) e_i - x_i x` of
`∇_{g_{S^n}} x^i` to the unit ball `B_1(0) ⊂ ℝ^{n+1}` (and all of `ℝ^{n+1}`). -/
noncomputable def conformalExtension {n : ℕ} (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ((1 + ‖x‖ ^ 2) / 2) • EuclideanSpace.single i 1 - (x i) • x

/-- A smooth vector field `Y` on a set `U ⊂ ℝ^{n+1}` is conformal (with respect to the
standard Euclidean metric) if there is a scalar function `σ` satisfying the conformal Killing
equation `⟨DY(x) u, v⟩ + ⟨u, DY(x) v⟩ = 2 σ(x) ⟨u, v⟩` for all `x ∈ U` and `u, v ∈ ℝ^{n+1}`. -/
def IsConformalVectorField {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Y : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ContDiffOn ℝ ⊤ Y U ∧
  ∃ σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
    ∀ x ∈ U, ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪fderiv ℝ Y x u, v⟫ + ⟪u, fderiv ℝ Y x v⟫ = 2 * σ x * ⟪u, v⟫

theorem main :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪sphericalGradCoord i x, x⟫ = 0 ∧
        ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
          ⟪v, x⟫ = 0 → ⟪sphericalGradCoord i x, v⟫ = v i) ∧
      ContDiff ℝ ⊤ (conformalExtension i) ∧
      IsConformalVectorField (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (conformalExtension i) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        conformalExtension i x = sphericalGradCoord i x) := by
  sorry

end OMA.S_mo_230618
