import Mathlib

/-!
# Question concerning Mellin transforms
[Source](https://mathoverflow.net/questions/154533)
-/

namespace OMA.S_mo_154533

theorem main :
    ∀ (a b σ C A : ℝ) (φ : ℂ → ℂ),
      a < σ → σ < b → 0 < σ →
      0 < C → 0 ≤ A → A < Real.pi / 2 →
      DifferentiableOn ℂ φ {s : ℂ | a < s.re ∧ s.re < b} →
      DifferentiableAt ℂ φ 0 →
      (∀ s : ℂ, a < s.re → s.re < b → ‖φ s‖ ≤ C * Real.exp (A * |s.im|)) →
      Complex.VerticalIntegrable (fun s => Complex.Gamma s * φ s) σ →
      Filter.Tendsto
        (mellinInv σ (fun s => Complex.Gamma s * φ s))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (φ 0)) := by
  sorry

end OMA.S_mo_154533
