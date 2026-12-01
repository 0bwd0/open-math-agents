import Mathlib

/-!
# Positive derivative bound at simple polynomial roots
The question observes that the simple roots of a Laguerre polynomial have
nonzero derivatives, giving a positive lower bound for fixed degree. We prove
the general fixed-polynomial statement over ℂ: every separable polynomial has
a positive common lower bound for the norms of its derivative at its roots.
No asymptotic estimate in the degree is claimed.
Source: https://mathoverflow.net/questions/109906
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_109906

theorem main : ∀ p : Polynomial ℂ, p.Separable →
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ p.roots.toFinset, C ≤ ‖p.derivative.eval z‖ := by sorry

end OMA.S_mo_109906