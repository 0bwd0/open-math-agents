import Mathlib

/-!
# An exponential obstruction for sparse integer kernels

The k-by-(k+1) integer matrix whose i-th row has entries 2 and −1 in
consecutive positions is sparse with entries bounded by 2. Its kernel
sequences satisfy x(i+1)=2*x(i). Any nonzero kernel vector has final
coordinate of absolute value at least 2^k, as shown here. Thus sparsity and
bounded coefficients alone do not give a dimension-independent bound on the
lengths of nonzero lattice vectors.

Source: https://mathoverflow.net/questions/387185
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_387185

theorem main : ∀ (k : ℕ) (x : ℕ → ℤ),
  (∀ i < k, x (i+1) = 2*x i) →
  x k = 2^k * x 0 ∧ (x 0 ≠ 0 → (2:ℤ)^k ≤ |x k|) := by sorry

end OMA.S_mo_387185