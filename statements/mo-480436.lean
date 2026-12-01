import Mathlib

/-!
# Restriction of an almost-complex structure to a complex structure on a sub-manifold?
[Source](https://mathoverflow.net/questions/480436)
-/

namespace OMA.S_mo_480436

abbrev M := Fin 6 → ℝ
abbrev N := Fin 4 → ℝ

/-- The smooth embedding of the 4-dimensional submanifold `N = ℝ⁴ × {0}` into `M = ℝ⁶`. -/
def inc (p : N) : M := ![p 0, p 1, p 2, p 3, 0, 0]

/-- The Nijenhuis tensor of an almost complex structure `J` on `E`, evaluated on
vector fields `X, Y` at a point `x`. -/
noncomputable def nijenhuis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → (E →L[ℝ] E)) (X Y : E → E) (x : E) : E :=
  VectorField.lieBracket ℝ X Y x
    + J x (VectorField.lieBracket ℝ (fun y => J y (X y)) Y x
           + VectorField.lieBracket ℝ X (fun y => J y (Y y)) x)
    - VectorField.lieBracket ℝ (fun y => J y (X y)) (fun y => J y (Y y)) x

/-- There exists a smooth non-integrable almost complex structure `J` on `M = ℝ⁶`
that restricts on the 4-dimensional embedded submanifold `N = ℝ⁴ × {0}` to an
integrable almost complex structure `J_N` (both having identically vanishing
Nijenhuis tensor on `N` and admitting a global holomorphic chart `N ≃L[ℝ] ℂ²`). -/
theorem main :
    ∃ (J : M → (M →L[ℝ] M)) (J_N : N → (N →L[ℝ] N)),
      ContDiff ℝ ⊤ J ∧
      (∀ x v, J x (J x v) = -v) ∧
      (∃ X Y : M → M, ContDiff ℝ ⊤ X ∧ ContDiff ℝ ⊤ Y ∧ ∃ x, nijenhuis J X Y x ≠ 0) ∧
      ContDiff ℝ ⊤ J_N ∧
      (∀ p v, J_N p (J_N p v) = -v) ∧
      (∀ p v, J (inc p) (inc v) = inc (J_N p v)) ∧
      (∀ X Y : N → N, ContDiff ℝ ⊤ X → ContDiff ℝ ⊤ Y → ∀ p, nijenhuis J_N X Y p = 0) ∧
      (∃ φ : N ≃L[ℝ] (Fin 2 → ℂ), ∀ p v, φ (J_N p v) = Complex.I • φ v) := by
  sorry

end OMA.S_mo_480436
