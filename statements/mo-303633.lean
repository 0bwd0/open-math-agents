import Mathlib

/-!
# Averaging the degree-one bar coboundary
MathOverflow question 303633 asks for an explicit contracting homotopy on
the rational bar cocomplex of a finite group. We verify its degree-one
component: averaging the degree-two coboundary of any one-cochain over the
second group argument recovers the original cochain. Higher degrees are not
formalized here.

Source: https://mathoverflow.net/questions/303633
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_303633

theorem main : ∀ {G : Type*} [Group G] [Fintype G] (f : G → ℚ) (g : G),
    (∑ h : G, (f h - f (g * h) + f g)) / Fintype.card G = f g := by sorry

end OMA.S_mo_303633
