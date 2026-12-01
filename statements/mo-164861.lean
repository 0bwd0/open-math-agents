import Mathlib
/-!
# A Gram determinant constraint for circle distances
For labeled points with angles θᵢ, the cosine of their intrinsic circle
distance is cos(θᵢ−θⱼ). The resulting matrix has diagonal one, is
symmetric, and every 3-by-3 principal minor is zero. Thus any unordered
set of distances from the question admits a labeling satisfying these
necessary equations.
Source: https://mathoverflow.net/questions/164861
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_164861

noncomputable def gram {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) : ℝ := Real.cos (θ i-θ j)

theorem main : ∀ (n : ℕ) (θ : Fin n → ℝ),
  (∀ i, gram θ i i=1) ∧ (∀ i j, gram θ i j=gram θ j i) ∧
  (∀ i j k, (!![gram θ i i, gram θ i j, gram θ i k;
                gram θ j i, gram θ j j, gram θ j k;
                gram θ k i, gram θ k j, gram θ k k] : Matrix (Fin 3) (Fin 3) ℝ).det=0) := by sorry
end OMA.S_mo_164861