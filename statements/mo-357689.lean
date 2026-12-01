import Mathlib
/-! # Interpolating multivariate polynomials from their partial derivatives
https://mathoverflow.net/questions/357689
-/
namespace OMA.S_mo_357689
open MvPolynomial
noncomputable def mixed {K : Type} [Field K] {n : ℕ} (a : Fin n → ℕ) (P : MvPolynomial (Fin n) K) :=
  (List.finRange n).foldr (fun j Q => (fun R => pderiv j R)^[a j] Q) P

def fits {K : Type} [Field K] {n m : ℕ} (a : Fin m → Fin n → ℕ) (p : Fin m → Fin n → K) (d : ℕ) : Prop :=
  ∀ v : Fin m → K, ∃ P : MvPolynomial (Fin n) K, P.totalDegree ≤ d ∧ ∀ i, eval (p i) (mixed (a i) P) = v i

theorem main : ∀ (K : Type) [Field K] (n m : ℕ), 0 < n → 0 < m → ∀ a : Fin m → Fin n → ℕ, ∃ d : ℕ, ∀ p : Fin m → Fin n → K, Function.Injective (fun i => (a i, p i)) → IsLeast {k | fits a p k} d := by sorry
end OMA.S_mo_357689
