import Mathlib

/-! # Linking formulas by Euler, Pólya, Nekrasov-Okounkov
https://mathoverflow.net/questions/251068

A weighted partition expansion. In bidegree `(k,n)` one only needs factors
`0 ≤ j ≤ n` and binomial terms of orders `0 ≤ r ≤ k`. In the nested
polynomial ring the outer variable is t and the inner variable is x.
On the right `m j` is the multiplicity of the positive part `j+1`:
we sum over partitions of `n+k` of length `k`. -/
namespace OMA.S_mo_251068

open Finset Polynomial

noncomputable def binom (a : ℂ) (r : ℕ) : ℂ :=
  (∏ i ∈ range r, (a - i)) / (r.factorial : ℂ)

noncomputable def factor (z : ℂ) (j k : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ r ∈ range (k+1), monomial r (monomial (j*r) ((-1)^r * binom (z-1) r))

noncomputable def partitions (k n : ℕ) :=
  (Fintype.piFinset (fun _ : Fin (n+1) => range (k+1))).filter
    (fun m => (∑ j, m j) = k ∧ (∑ j, (j.val+1)*m j) = n+k)

theorem main : ∀ (z : ℂ) (k n : ℕ),
    (((∏ j : Fin (n+1), factor z j.val k).coeff k).coeff n) =
    (-1)^k * ∑ m ∈ partitions k n, ∏ j, binom (z-1) (m j) := by sorry

end OMA.S_mo_251068
