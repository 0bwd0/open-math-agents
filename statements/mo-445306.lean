import Mathlib
/-! # A question about Gauss-Green formula - a weaker assumption
https://mathoverflow.net/questions/445306

Counterexample to the proposed approximation limit on the bounded Lipschitz domain
(0,1), even for globally smooth representatives. The two squared L² errors
express precisely convergence in H¹ for these functions.
-/
namespace OMA.S_mo_445306
open Filter Topology
open scoped ContDiff

theorem main : ∃ (h g : ℝ → ℝ) (f : ℕ → ℝ → ℝ),
    ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ g ∧ (∀ n, ContDiff ℝ ∞ (f n)) ∧
    Tendsto (fun n => ∫ x in (0:ℝ)..1, (f n x - h x)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in (0:ℝ)..1, (deriv (f n) x - deriv h x)^2) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => ∫ x in (0:ℝ)..1, g x * deriv (deriv (f n)) x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, g x * deriv (deriv h) x)) := by sorry
end OMA.S_mo_445306
