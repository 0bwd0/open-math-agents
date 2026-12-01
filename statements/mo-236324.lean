import Mathlib

/-! In finite-dimensional real coordinates, the tensor symmetry equation r+r^{21}=t is equivalent to its scalar evaluations on every pair of covectors. This is the linear-algebra step asked about in the CYBE question; Lie-theoretic identification of the Casimir is not formalized.
Source: https://mathoverflow.net/questions/236324
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_236324
open scoped BigOperators
theorem main : ∀ (n : ℕ) (r t : Matrix (Fin n) (Fin n) ℝ),
  r + r.transpose = t ↔ ∀ (x y : Fin n → ℝ),
    (∑ i, ∑ j, x i * y j * (r i j + r j i)) = ∑ i, ∑ j, x i * y j * t i j := by sorry
end OMA.S_mo_236324