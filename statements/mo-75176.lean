import Mathlib

/-! # Upper bounds on the terminating hypergeometric function ₃F₂ for stipulated parameters
https://mathoverflow.net/questions/75176
-/
namespace OMA.S_mo_75176

/-- The terminating ₃F₂(-m,-n,1/2;1,1;4), in binomial form: each negative
upper parameter contributes a signed binomial coefficient, and
4^k (1/2)_k / k! is the central binomial coefficient. -/
def hypergeom (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min m n + 1), m.choose k * n.choose k * k.centralBinom

theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    hypergeom m n ≤ min ((4*n + 1)^m) ((4*m + 1)^n) := by sorry

end OMA.S_mo_75176
