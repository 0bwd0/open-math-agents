import Mathlib

/-!
# Projection separation for a recurrent von Neumann algebra automorphism

Let a diffuse semifinite von Neumann algebra act on a complex Hilbert space.
Suppose a trace-preserving automorphism fixes no nontrivial projection and
every nonzero projection meets a positive iterate in a nonzero subspace.
The question asks whether some nonzero projection has its orthogonal
complement meet the image of its range in a nonzero subspace.

We use the bicommutant characterization of von Neumann algebras and the
Loewner order on their operators. The trace is an extended nonnegative
weight on the positive cone, with normality expressed on directed suprema.

Source: https://mathoverflow.net/questions/483269
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_483269

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A faithful normal semifinite trace, evaluated only on positive elements. -/
def IsFaithfulNormalSemifiniteTrace (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (τ : M → ℝ≥0∞) : Prop :=
  τ 0 = 0 ∧
  (∀ a b : M, 0 ≤ a → 0 ≤ b → τ (a + b) = τ a + τ b) ∧
  (∀ (c : NNReal) (a : M), 0 ≤ a → τ ((c : ℂ) • a) = (c : ℝ≥0∞) * τ a) ∧
  (∀ a : M, τ (star a * a) = τ (a * star a)) ∧
  (∀ a : M, 0 ≤ a → τ a = 0 → a = 0) ∧
  (∀ (S : Set M) (a : M), S.Nonempty → (∀ b ∈ S, 0 ≤ b) →
    DirectedOn (· ≤ ·) S → IsLUB S a → τ a = sSup (τ '' S)) ∧
  (∀ a : M, 0 ≤ a → τ a = sSup (τ '' {b : M | 0 ≤ b ∧ b ≤ a ∧ τ b < ⊤}))

/-- The subalgebra contains every operator commuting with its commutant. -/
def IsBicommutant (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ a : H →L[ℂ] H,
    (∀ b : H →L[ℂ] H, (∀ c ∈ M, Commute b c) → Commute a b) → a ∈ M

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Nontrivial H] (M : StarSubalgebra ℂ (H →L[ℂ] H)), IsBicommutant M →
      (∀ p : M, IsStarProjection p → p ≠ 0 →
        ∃ q : M, IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ q * p = q) →
      ∀ (τ : M → ℝ≥0∞), IsFaithfulNormalSemifiniteTrace M τ →
        ∀ Φ : M ≃⋆ₐ[ℂ] M, (∀ a : M, 0 ≤ a → τ (Φ a) = τ a) →
          (∀ p : M, IsStarProjection p → p ≠ 0 → Φ p = p → p = 1) →
          (∀ p : M, IsStarProjection p → p ≠ 0 →
            ∃ (k : ℕ) (x : H), 0 < k ∧ x ≠ 0 ∧
              p.val x = x ∧ ((Φ^[k]) p).val x = x) →
          ∃ (q : M) (x : H), IsStarProjection q ∧ q ≠ 0 ∧ x ≠ 0 ∧
            q.val x = 0 ∧ (Φ q).val x = x := by
  sorry

end OMA.S_mo_483269
