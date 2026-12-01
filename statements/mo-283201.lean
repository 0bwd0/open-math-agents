import Mathlib
/-! # Ideal classes of binary quadratic forms after a transformation
https://mathoverflow.net/questions/283201

We start with the chosen representative g=[p,m,n]. The class of the answer
is specified by an explicit proper representative: by Dirichlet composition,
the square of [p,B,p*C] is [p²,B,C] when p is coprime to B. Reversal of the
lattice orientation instead gives its inverse [p²,-B,C].
-/
namespace OMA.S_mo_283201

def Q (a b c x y : ℤ) := a*x^2+b*x*y+c*y^2

theorem main : ∀ (p m n u v w z : ℤ),
  (∃ q : ℕ, Nat.Prime q ∧ p = q) → 0 < p →
  IsCoprime p m → (¬ ∃ d : ℤ, d^2 = m^2-4*p*n) →
  (∀ x y : ℤ, p ∣ m*x+n*y ↔ ∃ i j : ℤ, x=u*i+w*j ∧ y=v*i+z*j) →
  u*z-w*v ≠ 0 →
  ∃ k B C e a b c d : ℤ,
    B=m+2*p*k ∧ IsCoprime p B ∧
    (∀ x y : ℤ, Q p m n (x+k*y) y = Q p B (p*C) x y) ∧
    (e=1 ∨ e= -1) ∧ u*z-w*v=e*p ∧ a*d-b*c=1 ∧
    ∀ x y : ℤ, Q p m n (u*x+w*y) (v*x+z*y) =
      p*Q (p^2) (e*B) C (a*x+b*y) (c*x+d*y) := by sorry
end OMA.S_mo_283201
