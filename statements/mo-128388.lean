import Mathlib
/-! # Bound for the degree of the field of definition for a closed point of a variety

https://mathoverflow.net/questions/128388

Over a finite field, there is a uniform bound for all nonempty affine schemes
presented in n variables by equations of total degree at most d.
-/
namespace OMA.S_mo_128388
open MvPolynomial
universe u
theorem main : ∀ (k : Type u) [Field k] [Finite k] (n d : ℕ), ∃ B : ℕ,
    ∀ (s : Set (MvPolynomial (Fin n) k)), (∀ f ∈ s, f.totalDegree ≤ d) →
    Ideal.span s ≠ ⊤ → ∃ M : Ideal (MvPolynomial (Fin n) k), M.IsMaximal ∧
      Ideal.span s ≤ M ∧ Module.Finite k (MvPolynomial (Fin n) k ⧸ M) ∧
      Module.finrank k (MvPolynomial (Fin n) k ⧸ M) ≤ B := by sorry
end OMA.S_mo_128388
