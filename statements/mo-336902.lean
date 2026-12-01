import Mathlib

/-!
# On the difference of conditional differential entropy of two correlated random variables
[Source](https://mathoverflow.net/questions/336902)

Formalization of the modified problem definition (Update 2):
$\mathbf{G}$ takes $N$ possible values following a discrete uniform distribution
($f_M(g) = 1/N$), and $\mathbf{S}$ is continuous with conditional pdf
$f(\mathbf{S} \mid \mathbf{G} = g) = \mathcal{N}(\mu_g, \sigma^2)$ centered at
distinct $\mu_g$ with $\sigma > 0$. The claimed inequality is
$h(\mathbf{S} \mid \mathbf{G}) - h(\mathbf{G} \mid \mathbf{S})
 = \sum_{g} \int_{\mathbb{R}} f(s, g) \log(f_M(g) / f(s))\,ds > 0$.
-/

namespace OMA.S_mo_336902

open MeasureTheory ProbabilityTheory

/-- Joint density $f(s, g) = f_M(g) f(s \mid g)$ for discrete uniform $\mathbf{G}$
on `Fin N` and conditional Gaussian $\mathcal{N}(\mu_g, \sigma^2)$. -/
noncomputable def jointDensity {N : ℕ} (μ : Fin N → ℝ) (σ : ℝ) (g : Fin N) (s : ℝ) : ℝ :=
  (1 / (N : ℝ)) * gaussianPDFReal (μ g) ⟨σ ^ 2, sq_nonneg σ⟩ s

/-- Marginal density $f(s) = \sum_{g} f(s, g)$ of the continuous variable $\mathbf{S}$. -/
noncomputable def marginalDensity {N : ℕ} (μ : Fin N → ℝ) (σ : ℝ) (s : ℝ) : ℝ :=
  ∑ g : Fin N, jointDensity μ σ g s

/-- The conditional entropy difference
$h(\mathbf{S} \mid \mathbf{G}) - h(\mathbf{G} \mid \mathbf{S})
 = \sum_{g} \int_{\mathbb{R}} f(s, g) \log(f_M(g) / f(s))\,ds$. -/
noncomputable def conditionalEntropyDiff {N : ℕ} (μ : Fin N → ℝ) (σ : ℝ) : ℝ :=
  ∑ g : Fin N, ∫ s : ℝ,
    jointDensity μ σ g s * Real.log ((1 / (N : ℝ)) / marginalDensity μ σ s)

theorem main :
    ∀ (N : ℕ), 2 ≤ N →
    ∀ (μ : Fin N → ℝ), Function.Injective μ →
    ∀ (σ : ℝ), 0 < σ →
      0 < conditionalEntropyDiff μ σ := by
  sorry

end OMA.S_mo_336902
