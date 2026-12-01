import Mathlib

/-! # Relation between solution of a linear program and its perturbation
https://mathoverflow.net/questions/107992 -/

namespace OMA.S_mo_107992
open scoped NNReal

/-- Maximum original distance over indices whose score deficit could be overcome. -/
noncomputable def radius {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (i : Fin m) (δ ε : ℝ) : ℝ≥0 := by
  classical
  exact Finset.univ.sup (fun j => if inner ℝ c (x i - x j) ≤
    δ * ‖x i - x j‖ + 2 * (‖c‖ + δ) * ε then ‖x i - x j‖₊ else 0)

theorem main : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
    ∀ (x y : Fin m → EuclideanSpace ℝ (Fin n))
      (c d : EuclideanSpace ℝ (Fin n)) (i k : Fin m) (δ ε : ℝ),
      x i ∈ (convexHull ℝ (Set.range x)).extremePoints ℝ →
      (∀ j, inner ℝ c (x j) ≤ inner ℝ c (x i)) →
      (∀ j, inner ℝ d (y j) ≤ inner ℝ d (y k)) →
      ‖c - d‖ < δ → (∀ j, ‖x j - y j‖ < ε) →
      ‖x i - y k‖ < (radius x c i δ ε : ℝ) + ε := by sorry

end OMA.S_mo_107992
