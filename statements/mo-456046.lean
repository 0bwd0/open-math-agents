import Mathlib
/-!
# Anticommuting complex structures and their eigenspaces
For the complexified tangent space in the question, two quaternionic
complex structures anticommute. The second structure exchanges the
+i and −i eigenspaces of the first; in particular their +i eigenspaces
have zero intersection. This holds in every finite dimension.
Source: https://mathoverflow.net/questions/456046
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_456046
abbrev V (n : ℕ) := Fin n → ℂ

theorem main : ∀ (n : ℕ) (I J : V n →ₗ[ℂ] V n),
  (∀ x, I (J x) = -J (I x)) → ∀ x,
  I x = Complex.I • x →
  I (J x) = (-Complex.I) • J x ∧ (J x = Complex.I • x → x = 0) := by sorry
end OMA.S_mo_456046