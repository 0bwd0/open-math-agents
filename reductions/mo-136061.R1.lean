import OMAStatements.S_mo_136061
import Mathlib.Tactic.LinearCombination

/-!
# From area minimization to a finite Fourier extremal problem

The origin is translated to remove the first harmonic. The nonnegativity
constraint is the radius of curvature of the support function. The weights
in the energy come from integrating the support function times that radius.
-/

namespace OMA.R_mo_136061_R1

open MeasureTheory OMA.S_mo_136061

/-- Geometric step. A minimum-area body has a centered support polynomial
whose coefficients maximize the Fourier energy over the whole feasible class. -/
def H1 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    ∀ K : Set (ℝ × ℝ), 0 < w → Admissible w N K →
      (∀ L, Admissible w N L → volume K ≤ volume L) →
      ∃ (o : ℝ × ℝ) (a b : ℕ → ℝ),
        (∀ t : ℝ, supportAt K o t = ∑ j ∈ Finset.range (N + 1),
          (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))) ∧
        feasible a b ∧ ∀ A B, feasible A B → energy A B ≤ energy a b

/-- Analytic step. Every maximizing coefficient vector has a single rotation
under which the sine coefficients vanish simultaneously. -/
def H2 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    0 < w → ∀ a b, feasible a b →
      (∀ A B, feasible A B → energy A B ≤ energy a b) →
      ∃ φ : ℝ, ∀ j ∈ Finset.range (N + 1),
        b j * Real.cos ((j : ℝ) * φ) = a j * Real.sin ((j : ℝ) * φ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_136061.main := by
  intro geom phases w N K hw hK hmin
  obtain ⟨o, a, b, repr, hab, hmax⟩ := geom w N K hw hK hmin
  obtain ⟨φ, hφ⟩ := phases w N hw a b hab hmax
  refine ⟨o, φ, fun j => a j * Real.cos ((j : ℝ) * φ) +
    b j * Real.sin ((j : ℝ) * φ), ?_⟩
  intro θ
  rw [repr]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_add, Real.cos_add, Real.sin_add]
  linear_combination Real.sin ((j : ℝ) * θ) * hφ j hj

end OMA.R_mo_136061_R1
