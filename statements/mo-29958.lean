import Mathlib

/-! # Eigenvalue Problems with Linear Constraints
https://mathoverflow.net/questions/29958

After identifying the two interface values, write the unknown as `(y,t)`,
where `t` is the common trace. The derivative jump row is `u y + c*t`.
For one-sided first differences, `c` is the sum of the two inverse mesh widths.
Replace the interface operator row by the jump row (zero mass on that row).
Eliminating the trace gives an ordinary eigenproblem on the retained nodes.
If the old interface row must also be kept, there is one extra residual test.
-/
namespace OMA.S_mo_29958

abbrev Nodes (n : ℕ) := Fin n → ℝ

noncomputable def liftTrace {n : ℕ} (u : Nodes n →ₗ[ℝ] ℝ) (c : ℝ) :
    Nodes n →ₗ[ℝ] Nodes n × ℝ :=
  (LinearMap.id : Nodes n →ₗ[ℝ] Nodes n).prod ((-c⁻¹) • u)

noncomputable def reduced {n : ℕ} (A : Nodes n × ℝ →ₗ[ℝ] Nodes n × ℝ)
    (u : Nodes n →ₗ[ℝ] ℝ) (c : ℝ) : Nodes n →ₗ[ℝ] Nodes n :=
  (LinearMap.fst ℝ (Nodes n) ℝ).comp (A.comp (liftTrace u c))

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (A : Nodes n × ℝ →ₗ[ℝ] Nodes n × ℝ)
    (u : Nodes n →ₗ[ℝ] ℝ) (c : ℝ), c ≠ 0 → ∀ L : ℝ,
    ((∃ x : Nodes n × ℝ, x ≠ 0 ∧ (A x).1 = L • x.1 ∧ u x.1 + c * x.2 = 0) ↔
      ∃ y : Nodes n, y ≠ 0 ∧ reduced A u c y = L • y) ∧
    ((∃ x : Nodes n × ℝ, x ≠ 0 ∧ A x = L • x ∧ u x.1 + c * x.2 = 0) ↔
      ∃ y : Nodes n, y ≠ 0 ∧ reduced A u c y = L • y ∧
        (A (liftTrace u c y)).2 = L * (liftTrace u c y).2) := by sorry

end OMA.S_mo_29958
