import Mathlib

/-! # Bound on degree of certain polynomials
Source: https://mathoverflow.net/questions/187652
-/
namespace OMA.S_mo_187652

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℝ

def sphere (n : ℕ) : Set (Fin n → ℝ) := {x | (∑ j, (x j - (1/2 : ℝ))^2) = (n : ℝ)/4}

def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, x j = 0 ∨ x j = 1}

def cert {n m : ℕ} (S : Set (Fin n → ℝ)) (f g : Fin m → P n) :=
  ∀ x ∈ S, MvPolynomial.eval x (∑ i, f i * g i) ≠ 0

/-- On the sphere (and more generally on any real locus containing the cube),
the given degrees are componentwise upper bounds in case A; in case B even
unrestricted degrees are impossible. Zero is a sharp universal lower bound:
for every positive dimension and every positive degree there is a pair of
that degree, each with a zero on the sphere, admitting constant multipliers. -/
theorem main :
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ (S : Set (Fin n → ℝ)),
      (S = sphere n ∨ cube n ⊆ S) → ∀ (f : Fin m → P n),
      (∀ i, ∃ x ∈ S, MvPolynomial.eval x (f i) = 0) →
      ((∀ x ∈ S, ∃ i, MvPolynomial.eval x (f i) ≠ 0) →
        ∃ g, (∀ i, (g i).totalDegree ≤ (f i).totalDegree) ∧ cert S f g) ∧
      ((∃ x ∈ S, ∀ i, MvPolynomial.eval x (f i) = 0) → ¬ ∃ g, cert S f g)) ∧
    (∀ n d : ℕ, 0 < n → 0 < d → ∃ f g : Fin 2 → P n,
      (∀ i, (f i).totalDegree = d ∧ ∃ x ∈ sphere n, MvPolynomial.eval x (f i) = 0) ∧
      (∀ i, (g i).totalDegree = 0) ∧ cert (sphere n) f g) := by sorry

end OMA.S_mo_187652
