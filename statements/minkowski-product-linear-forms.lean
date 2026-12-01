import Mathlib

/-!
# Minkowski's conjecture on the product of inhomogeneous linear forms

Source: H. Minkowski (proved by him for `n = 2`); statement as in the Encyclopedia of
Mathematics, *Minkowski hypothesis*, https://encyclopediaofmath.org/wiki/Minkowski_hypothesis,
and C. T. McMullen, *Minkowski's conjecture, well-rounded lattices and topological dimension*,
J. Amer. Math. Soc. 18 (2005), 711–734. Status: proved for `n ≤ 9` through Woods' conjecture
and McMullen's theorem (`n = 9`: L. Kathuria and M. Raka, arXiv:1410.5743; `n = 10` claimed in
arXiv:2009.09992), and for `n ≤ 42` by a computer-assisted induction on the dimension in
O. Ordentlich, B. Klartag, B. Weiss, *Minkowski's conjecture in dimensions at most 42* (working
draft dated 6 September 2026,
https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf).
Open for every `n ≥ 43`; Woods' conjecture, the classical route, is false for `n ≥ 30`
(O. Regev, U. Shapira, B. Weiss, Duke Math. J. 166 (2017)).

Statement: let `L₁, …, Lₙ` be real linear forms in `n` variables with determinant `Δ ≠ 0`, and
let `c₁, …, cₙ` be real numbers. Then there are integers `x₁, …, xₙ` with
`∏ᵢ |Lᵢ(x) − cᵢ| ≤ |Δ| / 2ⁿ`.

Modelling choices:
* The forms are the rows of a real `n × n` matrix `A` with `det A ≠ 0`, so `Lᵢ(x) = (A x)ᵢ`
  (`Matrix.mulVec A x`), and the integer point `x` is `u : Fin n → ℤ` cast to `ℝ`.
* The conjecture is stated for every `n` at once (for `n = 0` it reads `1 ≤ 1`).
-/

namespace OMA.S_minkowski_product_linear_forms

/-- Minkowski: for a nonsingular real `n × n` matrix `A` and any `c ∈ ℝⁿ` there is an integer
vector `u` with `∏ᵢ |(A u)ᵢ - cᵢ| ≤ |det A| / 2ⁿ`. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ u : Fin n → ℤ,
      ∏ i, |Matrix.mulVec A (fun j => (u j : ℝ)) i - c i| ≤ |A.det| / 2 ^ n := by
  sorry

end OMA.S_minkowski_product_linear_forms
