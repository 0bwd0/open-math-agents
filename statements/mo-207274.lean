import Mathlib

/-!
# Writing a function as a sum of functions of bounded diameter
[Source](https://mathoverflow.net/questions/207274)
-/

namespace OMA.S_mo_207274

/-- A function `f : ℝ → ℝ` is `D`-basic if it is supported on at most two points `x₁, x₂`
at distance at most `D`, takes nonnegative values `p₁, p₂` there, and satisfies `p₁ * x₁ + p₂ * x₂ = 0`. -/
def IsDBasic (D : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ x₁ x₂ p₁ p₂ : ℝ, 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ |x₁ - x₂| ≤ D ∧
    p₁ * x₁ + p₂ * x₂ = 0 ∧
    f x₁ = p₁ ∧ f x₂ = p₂ ∧ ∀ x, x ≠ x₁ → x ≠ x₂ → f x = 0

/-- `InFD D f` holds if `f` is a finite sum of `D`-basic functions. -/
def InFD (D : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (fs : Fin n → ℝ → ℝ),
    (∀ i, IsDBasic D (fs i)) ∧ (∀ x, f x = ∑ i, fs i x)

open Classical in
theorem main :
    ∀ (D : ℝ), 0 < D → ∀ (f : ℝ → ℝ),
      InFD D f ↔
        ∃ S : Finset ℝ,
          (∀ x, x ∉ S → f x = 0) ∧
          (∀ x, 0 ≤ f x) ∧
          (∑ x ∈ S, x * f x = 0) ∧
          (∀ t : ℝ,
            ∑ x ∈ S.filter (fun x => x < 0 ∧ x ≤ t - D), (-x) * f x ≤
            ∑ y ∈ S.filter (fun y => 0 < y ∧ y ≤ t), y * f y) := by
  sorry

end OMA.S_mo_207274
