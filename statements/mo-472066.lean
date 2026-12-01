import Mathlib

/-!
# A sequence of conformal metrics with bounded negative curvatures on the disc
[Source](https://mathoverflow.net/questions/472066)
-/

namespace OMA.S_mo_472066

def unitDisk : Set (ℝ × ℝ) := { p | p.1 ^ 2 + p.2 ^ 2 < 1 }

noncomputable def laplacian (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 f p ![(1, 0), (1, 0)] + iteratedFDeriv ℝ 2 f p ![(0, 1), (0, 1)]

noncomputable def gaussianCurvature (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-ρ p) * (-1 - (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 / 8 * laplacian ρ p)

noncomputable def isCompleteMetric (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ),
    ContDiffOn ℝ 1 γ (Set.Ico 0 1) →
    (∀ t ∈ Set.Ico 0 1, γ t ∈ unitDisk) →
    (∀ K ⊆ unitDisk, IsCompact K → ∃ t₀ ∈ Set.Ico 0 1, ∀ t ∈ Set.Ico t₀ 1, γ t ∉ K) →
    ∀ L : ℝ, ∃ T ∈ Set.Ico 0 1,
      L < ∫ t in (0 : ℝ)..T,
        Real.exp (ρ (γ t) / 2) * (2 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
          Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2)

def convergesCInftyOnCompact (ρseq : ℕ → ℝ × ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ K ⊆ unitDisk, IsCompact K → ∀ j : ℕ,
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (ρseq k)) (iteratedFDeriv ℝ j ρ) Filter.atTop K

theorem main :
    ∀ (m M : ℝ), 0 < m → m ≤ M →
    ∀ (ρ : ℕ → ℝ × ℝ → ℝ),
      (∀ n, ContDiffOn ℝ ⊤ (ρ n) unitDisk) →
      (∀ n, isCompleteMetric (ρ n)) →
      (∀ n, ∀ p ∈ unitDisk, -M ≤ gaussianCurvature (ρ n) p ∧ gaussianCurvature (ρ n) p ≤ -m) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧
        ∃ (ρ_lim : ℝ × ℝ → ℝ),
          ContDiffOn ℝ ⊤ ρ_lim unitDisk ∧
          isCompleteMetric ρ_lim ∧
          convergesCInftyOnCompact (fun k => ρ (φ k)) ρ_lim := by
  sorry

end OMA.S_mo_472066
