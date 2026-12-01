import Mathlib

/-!
# Question on a generalized Dirichlet series
[Source](https://mathoverflow.net/questions/294627)
-/

namespace OMA.S_mo_294627

noncomputable def S (x : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-x * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))

theorem main :
    (∀ x : ℝ, 0 < x →
      Summable (fun p : ℤ × ℤ => Real.exp (-x * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) ∧
    (∀ x : ℝ, 0 < x →
      (2 * S (2 * x) = S x ↔
        (∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1},
          (1 + Real.exp (x * Real.sqrt ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2)))⁻¹) = 1)) ∧
    (∃! x : ℝ, 0 < x ∧ 2 * S (2 * x) = S x) := by
  sorry

end OMA.S_mo_294627
