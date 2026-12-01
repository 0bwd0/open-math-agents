import Mathlib

/-!
# When does this method for integrals of fractional/integer parts work?
[Source](https://mathoverflow.net/questions/140084)
-/

namespace OMA.S_mo_140084

open MeasureTheory

/-- Agno's formula for the fractional part using the principal branch of the complex logarithm. -/
noncomputable def F (x : ℝ) : ℂ :=
  Complex.I * Complex.log (-Complex.exp (-2 * Complex.I * Real.pi * x)) / (2 * Real.pi) + 1 / 2

/-- Agno's formula for the integer part (floor) using the principal branch of the complex logarithm. -/
noncomputable def I_part (x : ℝ) : ℂ :=
  x - Complex.I * Complex.log (-Complex.exp (-2 * Complex.I * Real.pi * x)) / (2 * Real.pi) - 1 / 2

/-- Agno's formula for the fractional part evaluated on the `k`-th branch `log(z) + 2πik`. -/
noncomputable def F_branch (k : ℤ) (x : ℝ) : ℂ :=
  Complex.I *
      (Complex.log (-Complex.exp (-2 * Complex.I * Real.pi * x)) +
        2 * Real.pi * Complex.I * k) / (2 * Real.pi) + 1 / 2

theorem main :
    -- 1. Pointwise exactness for the principal branch (and hence Q1a: definite integrals always agree)
    (∀ x : ℝ, F x = ((Int.fract x : ℝ) : ℂ) ∧ I_part x = ((⌊x⌋ : ℤ) : ℂ)) ∧
    (∀ (f : ℂ → ℂ) (a b : ℝ),
      ∫ x in a..b, f (F x) = ∫ x in a..b, f ((Int.fract x : ℝ) : ℂ)) ∧
    -- 2. Disproof of Q1b: changing the branch of log need not preserve the integral mod 1
    (∃ (f : ℂ → ℂ) (k : ℤ) (a b : ℝ), Continuous f ∧
      ∀ m : ℤ, (∫ x in a..b, f (F_branch k x)) - (∫ x in a..b, f ((Int.fract x : ℝ) : ℂ)) ≠ (m : ℂ)) ∧
    -- 3. Q2 (finite sums): ∫_a^b f(I(x)) dx = ∑_{n=a}^{b-1} f(n) for integers a ≤ b
    (∀ (f : ℂ → ℂ) (a b : ℤ), a ≤ b →
      ∫ x in (a : ℝ)..(b : ℝ), f (I_part x) = ∑ n ∈ Finset.Ico a b, f (n : ℂ)) ∧
    -- 4. Q2 (infinite series, e.g. ζ(s)): ∫_a^∞ f(I(x)) dx = ∑_{n=0}^∞ f(a + n) under absolute summability
    (∀ (f : ℂ → ℂ) (a : ℤ), Summable (fun n : ℕ => ‖f ((a + n : ℤ) : ℂ)‖) →
      ∫ x in Set.Ici (a : ℝ), f (I_part x) = ∑' n : ℕ, f ((a + n : ℤ) : ℂ)) ∧
    -- 5. Local derivatives away from ℤ (explaining symbolic CAS/FTC failures: F'(x) = 1, I'(x) = 0)
    (∀ x : ℝ, (∀ n : ℤ, x ≠ (n : ℝ)) →
      HasDerivAt F 1 x ∧ HasDerivAt I_part 0 x) := by
  sorry

end OMA.S_mo_140084
