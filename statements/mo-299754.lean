import Mathlib

namespace OMA.S_mo_299754

/-- https://mathoverflow.net/questions/299754
If a nonzero complex-valued function transforms by a scalar multiplier under a
group action, that multiplier must preserve identity and multiplication, and
its values are nonzero. This is a necessary algebraic condition for the
proposed S³ transformation law; no classification of spherical harmonics or
Schwartz functions is asserted.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (G X : Type*) [Group G] [MulAction G X] (f : X → ℂ) (Y : G → ℂ),
    (∀ g x, f (g • x) = Y g * f x) → (∃ x, f x ≠ 0) →
    Y 1 = 1 ∧ (∀ g h, Y (g * h) = Y g * Y h) ∧ ∀ g, Y g ≠ 0 := by
  sorry

end OMA.S_mo_299754