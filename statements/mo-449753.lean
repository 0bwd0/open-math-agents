import Mathlib

namespace OMA.S_mo_449753

def bump (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - |x - ((n : ℝ) + 1)|)

/-- Source: https://mathoverflow.net/questions/449753
The standard translated triangular bumps on the positive half-line are
pairwise separated in the uniform metric: for distinct indices they differ
by one at a nonnegative point, while each takes values in [0,1]. This is the
pointwise ingredient of the failure of compactness by translation. Sobolev
membership, uniform H¹ bounds, and noncompactness are not formalized here. -/
theorem main :
    (∀ n x, 0 ≤ bump n x ∧ bump n x ≤ 1) ∧
    (∀ m n, m ≠ n → ∃ x : ℝ, 0 ≤ x ∧ |bump m x - bump n x| = 1) := by
  sorry

end OMA.S_mo_449753