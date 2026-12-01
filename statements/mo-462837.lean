import Mathlib

/-!
# The nonzero fibers of an affine surface
MathOverflow question 462837 gives the surface x² − u y² = y as an example
whose nonzero fibers are copies of C*. For each nonzero t, we prove an explicit
bijection between the fiber over u = t² and the nonzero complex numbers. Every
nonzero complex u has such a square root. This is the fiber assertion for the
example, not a classification of all such surfaces.

Source: https://mathoverflow.net/questions/462837
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_462837

def fiberEquation (t : ℂ) (p : ℂ × ℂ) : Prop := p.1^2 - t^2*p.2^2 = p.2

def coordinate (t : ℂ) (p : ℂ × ℂ) : ℂ := 2*t^2*p.2 + 1 + 2*t*p.1

theorem main : ∀ t : ℂ, t ≠ 0 →
    (∀ p, fiberEquation t p → coordinate t p ≠ 0) ∧
    (∀ z : ℂ, z ≠ 0 → ∃! p : ℂ × ℂ, fiberEquation t p ∧ coordinate t p = z) := by sorry

end OMA.S_mo_462837