import Mathlib

namespace OMA.S_mo_154976

noncomputable def Q (x y : ℝ) := (x + y/2)^2 + y^2

/-- Source: https://mathoverflow.net/questions/154976
For the nontrivial involution T(x,y)=(x+y,-y), the positive definite
quadratic form Q(x,y)=(x+y/2)²+y² is invariant under T and strictly convex.
Its square root is the associated equivalent strictly convex Euclidean norm,
although the norm axioms and equivalence are not formalized here. This gives
a concrete power-bounded example rather than a general criterion. -/
theorem main :
    (∀ x y : ℝ, Q (x+y) (-y) = Q x y ∧ (x+y)+(-y)=x ∧ -(-y)=y) ∧
    (∀ x y : ℝ, 0 ≤ Q x y ∧ (Q x y = 0 ↔ x = 0 ∧ y = 0)) ∧
    (∀ x y a b : ℝ, (x ≠ a ∨ y ≠ b) →
      Q ((x+a)/2) ((y+b)/2) < (Q x y + Q a b)/2) := by
  sorry

end OMA.S_mo_154976