import Mathlib

/-!
# A two-dimensional projection calculation

For the two-dimensional case of the question, let the normal vector be
(c,s), and use the perpendicular unit vector (-s,c). Its Rayleigh quotient
for the diagonal matrix with entries a ≤ b is a*s²+b*c². This gives
interlacing and exact formulas relating the squared coordinates to that
quotient. The identification of this quotient as the eigenvalue of PAP is
not formalized here.

Source: https://mathoverflow.net/questions/350709
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_350709

theorem main : ∀ a b c s : ℝ, a ≤ b → c^2+s^2=1 →
  let μ := a*s^2+b*c^2
  a ≤ μ ∧ μ ≤ b ∧ (b-a)*s^2 = b-μ ∧ (b-a)*c^2 = μ-a := by sorry

end OMA.S_mo_350709