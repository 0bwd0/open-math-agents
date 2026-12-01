import Mathlib

/-!
# Equivalence of score function expressions in SDE-based generative modeling
[Source](https://mathoverflow.net/questions/451877)

Let $\mathbf{x}(0)$ have prior probability distribution $\mu$ on a measurable space $\alpha$, and let
$p(x, x_0) = p_{0t}(x \mid x_0) > 0$ be the transition density on a real Hilbert space $E$ (such as
$\mathbb{R}^d$). Under standard dominated differentiation hypotheses on a neighborhood of $x$, the
posterior expectation of the conditional score $\nabla_x \log p_{0t}(x \mid \mathbf{x}(0))$ under
the Bayes posterior $\mu(\cdot \mid x)$ equals the marginal score
$\nabla_x \log \mathbb{E}_{\mathbf{x}(0)}[p_{0t}(x \mid \mathbf{x}(0))]$.
-/

namespace OMA.S_mo_451877

open MeasureTheory
open scoped Topology

/-- The marginal density $p_t(x) = \mathbb{E}_{\mathbf{x}(0)}[p_{0t}(x \mid \mathbf{x}(0))]$. -/
noncomputable def marginalDensity {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : E → α → ℝ) (x : E) : ℝ :=
  ∫ x₀, p x x₀ ∂μ

/-- The Bayes posterior distribution of $\mathbf{x}(0)$ given $\mathbf{x}(t) = x$, with density
$x_0 \mapsto p_{0t}(x \mid x_0) / p_t(x)$ with respect to the prior $\mu$. -/
noncomputable def posteriorMeasure {α E : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : E → α → ℝ) (x : E) : Measure α :=
  μ.withDensity (fun x₀ => ENNReal.ofReal (p x x₀ / marginalDensity μ p x))

theorem main :
    ∀ {α E : Type*} [MeasurableSpace α]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (μ : Measure α) [IsProbabilityMeasure μ]
      (p : E → α → ℝ) (x : E) (s : Set E) (bound : α → ℝ),
      s ∈ 𝓝 x →
      (∀ y ∈ s, ∀ x₀, 0 < p y x₀) →
      (∀ y ∈ s, Measurable (p y)) →
      Integrable (p x) μ →
      (∀ x₀, ∀ y ∈ s, DifferentiableAt ℝ (fun z => p z x₀) y) →
      AEStronglyMeasurable (fun x₀ => gradient (fun z => p z x₀) x) μ →
      Integrable bound μ →
      (∀ᵐ x₀ ∂μ, ∀ y ∈ s, ‖gradient (fun z => p z x₀) y‖ ≤ bound x₀) →
      ∫ x₀, gradient (fun z => Real.log (p z x₀)) x ∂(posteriorMeasure μ p x) =
        gradient (fun z => Real.log (marginalDensity μ p z)) x := by
  sorry

end OMA.S_mo_451877
