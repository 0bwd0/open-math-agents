import Mathlib

namespace OMA.S_mo_161823

/-- Source: https://mathoverflow.net/questions/161823
The three-dimensional coordinate form of Cartan's lemma: if the dx coefficient
of alpha is nonzero and beta wedge alpha is zero, gamma=(p/a)dy+(q/a)dz
satisfies alpha wedge gamma=beta. This identity gives the local algebraic
formula; analytic dependence and global patching are not formalized. -/
theorem main : ∀ a b c p q r : ℝ, a ≠ 0 → a*r-b*q+c*p=0 →
    a*(p/a)=p ∧ a*(q/a)=q ∧ b*(q/a)-c*(p/a)=r := by
  sorry

end OMA.S_mo_161823