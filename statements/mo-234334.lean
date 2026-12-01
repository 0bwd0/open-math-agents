import Mathlib
/-! # Sign of bivariate polynomial evaluated over two algebraic numbers
https://mathoverflow.net/questions/234334
-/
namespace OMA.S_mo_234334
open Polynomial
/-- The open rational interval isolates the indicated root. -/
def Isolates (g : ℤ[X]) (l r : ℚ) (a : ℝ) : Prop :=
  Squarefree g ∧ (l : ℝ) < a ∧ a < (r : ℝ) ∧ aeval a g = 0 ∧
    ∀ x : ℝ, (l : ℝ) < x → x < (r : ℝ) → aeval x g = 0 → x = a
/-- Substitute two rational univariate polynomials into an iterated polynomial. -/
noncomputable def subst (f : Polynomial (Polynomial ℤ)) (u v : ℚ[X]) : ℚ[X] :=
  f.eval₂ (eval₂RingHom (Int.castRingHom ℚ[X]) v) u
/-- Each trial is a univariate real feasibility test, involving rational polynomials only. -/
def Trial (g h : ℤ[X]) (l r m n : ℚ) (f : Polynomial (Polynomial ℤ))
    (s : Ordering) (u v : ℚ[X]) : Prop := ∃ t : ℝ,
  aeval t (g.eval₂ (Int.castRingHom ℚ[X]) u) = 0 ∧
  aeval t (h.eval₂ (Int.castRingHom ℚ[X]) v) = 0 ∧
  (l : ℝ) < aeval t u ∧ aeval t u < (r : ℝ) ∧
  (m : ℝ) < aeval t v ∧ aeval t v < (n : ℝ) ∧
  compare (aeval t (subst f u v)) 0 = s
/-- Dovetail the three signs and all rational polynomial pairs; a successful
univariate test exists exactly for the correct sign. -/
theorem main : ∀ (g h : ℤ[X]) (l r m n : ℚ) (a b : ℝ),
  Isolates g l r a → Isolates h m n b → ∀ (f : Polynomial (Polynomial ℤ)) (s : Ordering),
  compare (f.eval₂ (eval₂RingHom (Int.castRingHom ℝ) b) a) 0 = s ↔
    ∃ u v : ℚ[X], Trial g h l r m n f s u v := by sorry
end OMA.S_mo_234334
