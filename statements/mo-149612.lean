import Mathlib
/-! # Is Eisenstein's map from binary cubic forms really injective when Δ > 0?
https://mathoverflow.net/questions/149612
-/
namespace OMA.S_mo_149612
abbrev Cub := ℤ × ℤ × ℤ × ℤ
abbrev Quad := ℤ × ℤ × ℤ
def disc : Cub → ℤ
  | (a,b,c,d) => b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
def hess : Cub → Quad
  | (a,b,c,d) => (b^2-3*a*c,b*c-9*a*d,c^2-3*b*d)
/-- Coefficients after substituting (px+qy,rx+sy). -/
def subC (p q r s : ℤ) : Cub → Cub
  | (a,b,c,d) => (a*p^3+b*p^2*r+c*p*r^2+d*r^3,3*a*p^2*q+b*(p^2*s+2*p*q*r)+c*(2*p*r*s+q*r^2)+3*d*r^2*s,3*a*p*q^2+b*(2*p*q*s+q^2*r)+c*(p*s^2+2*q*r*s)+3*d*r*s^2,a*q^3+b*q^2*s+c*q*s^2+d*s^3)
def subQ (p q r s : ℤ) : Quad → Quad
  | (a,b,c) => (a*p^2+b*p*r+c*r^2,2*a*p*q+b*(p*s+q*r)+2*c*r*s,a*q^2+b*q*s+c*s^2)
def eqC (F G : Cub) := ∃ p q r s, p*s-q*r=1 ∧ subC p q r s F=G
def eqQ (F G : Quad) := ∃ p q r s, p*s-q*r=1 ∧ subQ p q r s F=G
theorem main : ∀ F G, 0 < disc F → 0 < disc G → eqQ (hess F) (hess G) → eqC F G := by sorry
end OMA.S_mo_149612
