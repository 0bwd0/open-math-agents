import Mathlib
/-! # Shifted moments of a uniform density
When f is the indicator of [0,1], its entry in the moment matrix asked about
is ∫₀¹(x+k)ⁿ dx. This equals ((k+1)ⁿ⁺¹-kⁿ⁺¹)/(n+1) for every real shift k
and natural n, giving an explicit matrix family.
Source: https://mathoverflow.net/questions/427521
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_427521
theorem main : ∀ (k : ℝ) (n : ℕ),
  (∫ x in (0:ℝ)..1, (x+k)^n) = ((k+1)^(n+1)-k^(n+1))/(n+1) := by sorry
end OMA.S_mo_427521