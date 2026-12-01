import Mathlib

/-! # Simulating Fisher Equation (FKPP)
https://mathoverflow.net/questions/287223

Forward Euler on a periodic rectangular grid of spacing h in both directions.
The five-point diffusion stencil and the local logistic reaction give an explicit
simulation whose values remain population fractions under a CFL bound. -/
namespace OMA.S_mo_287223

abbrev Grid (m n : ℕ) := ZMod m → ZMod n → ℝ

noncomputable def simulate {m n : ℕ} (D r h dt : ℝ) (u₀ : Grid m n) : ℕ → Grid m n
  | 0 => u₀
  | k+1 => fun i j =>
    let u := simulate D r h dt u₀ k
    u i j + (D*dt/h^2) * (u (i+1) j + u (i-1) j + u i (j+1) + u i (j-1) - 4*u i j)
      + dt*r*u i j*(1-u i j)

theorem main : ∀ (m n : ℕ), 3 ≤ m → 3 ≤ n → ∀ (D r h dt : ℝ),
    0 < D → 0 < r → 0 < h → 0 < dt → 4*(D*dt/h^2) + dt*r ≤ 1 →
    ∀ u₀ : Grid m n, (∀ i j, u₀ i j ∈ Set.Icc 0 1) →
    ∀ k i j, simulate D r h dt u₀ k i j ∈ Set.Icc 0 1 := by sorry
end OMA.S_mo_287223
