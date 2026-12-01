import Mathlib

/-!
# How to extend this sum involving generalized harmonic numbers?
[Source](https://mathoverflow.net/questions/428554)
-/

namespace OMA.S_mo_428554

/-- Discrete generalized harmonic numbers `H_n^(r) = ∑_{k=1}^n 1 / k^r`. -/
noncomputable def H_nat (r n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ r

/-- Discrete sum `G_n^(r) = ∑_{k=1}^n H_k^(r) / k`. -/
noncomputable def G_nat (r n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, H_nat r k / (k : ℝ)

/-- Natural extension of `H_n^(r)` to `x ≥ 0` via the series
`∑_{j=0}^∞ (1 / (j + 1)^r - 1 / (j + 1 + x)^r)`. -/
noncomputable def H_ext (r : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, ((1 : ℝ) / ((j : ℝ) + 1) ^ r - (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r)

/-- Natural extension of `G_n^(r)` to `x ≥ 0` via the series
`∑_{k=0}^∞ (H_ext r (k + 1) / (k + 1) - H_ext r (k + 1 + x) / (k + 1 + x))`. -/
noncomputable def G_ext (r : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ,
    (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
      H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x))

theorem main :
    (∀ (r : ℕ), 1 ≤ r →
      (∀ x : ℝ, 0 ≤ x →
        Summable (fun k : ℕ =>
          H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
          H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x))) ∧
      (∀ n : ℕ, G_ext r (n : ℝ) = G_nat r n) ∧
      (∀ x : ℝ, 0 ≤ x →
        G_ext r (x + 1) - G_ext r x = H_ext r (x + 1) / (x + 1)) ∧
      MonotoneOn (G_ext r) (Set.Ici 0) ∧
      (∀ f : ℝ → ℝ,
        f 0 = 0 →
        (∀ x : ℝ, 0 ≤ x → f (x + 1) - f x = H_ext r (x + 1) / (x + 1)) →
        MonotoneOn f (Set.Ici 0) →
        ∀ x : ℝ, 0 ≤ x → f x = G_ext r x)) ∧
    (∀ x : ℝ, 0 ≤ x →
      G_ext 1 x = ((H_ext 1 x) ^ 2 + H_ext 2 x) / 2) := by
  sorry

end OMA.S_mo_428554
