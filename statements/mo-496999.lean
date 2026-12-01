import Mathlib
/-! # On the elliptic nome expansion of Weierstrass
https://mathoverflow.net/questions/496999

Work in the rescaled variable x = 16 z^4. H is the coefficient sequence of
₂F₁(1/2,1/2;1;x), B the harmonic factor. D n is the coefficient of x^(n+1)
in the exponent (formal series division); E is its exponential, computed by
the formal derivative identity. Thus the nome is z times E evaluated at x.
-/
namespace OMA.S_mo_496999
noncomputable def R (n : ℕ) : ℝ := ((2*(n:ℝ)+1)/(2*(n:ℝ)+2))^2
noncomputable def H : ℕ → ℝ
  | 0 => 1
  | n+1 => R n * H n
noncomputable def B : ℕ → ℝ
  | 0 => 0
  | n+1 => B n + 1/((2*(n:ℝ)+2)*(2*(n:ℝ)+1))
noncomputable def D (n : ℕ) : ℝ := H (n+1) * B (n+1) - ∑ i : Fin n, H (n-i.val) * D i.val
termination_by n
noncomputable def E : ℕ → ℝ
  | 0 => 1
  | n+1 => (∑ i : Fin (n+1), ((n-i.val:ℕ)+1:ℝ) * D (n-i.val) * E i.val) / ((n:ℝ)+1)
termination_by n => n
noncomputable def a (n : ℕ) : ℝ := if n % 4 = 1 then 16^(n/4) * E (n/4) else 0
theorem main : ∀ n : ℕ, 1 ≤ n → |a n| ≤ 2^n := by sorry
end OMA.S_mo_496999
