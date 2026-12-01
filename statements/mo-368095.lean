import Mathlib

/-! # Estimating a combinatorial summation regarding multinomial distribution
https://mathoverflow.net/questions/368095 -/
namespace OMA.S_mo_368095

open scoped BigOperators

/-- A multiset of size `B*m` specifies the vector of occupancies. Its number of
orderings is the multinomial coefficient. -/
noncomputable def mass (K B m : ℕ) (p : Fin K → ℝ) : ℝ :=
  ∑ s ∈ ((Finset.univ : Finset (Fin K)).sym (B*m)).filter
    (fun (s : Sym (Fin K) (B*m)) => ∀ i : Fin K, B ∣ (s : Multiset (Fin K)).count i),
    ((s : Multiset (Fin K)).countPerms : ℝ) * ∏ i, p i ^ (s : Multiset (Fin K)).count i

theorem main : ∀ (K B m : ℕ), 0 < K → 0 < B → 0 < m → ∀ p : Fin K → ℝ,
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    (mass K B m p : ℂ) = (∑ t : Fin K → Fin B,
      (∑ i, (p i : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / B)) ^ (t i).val) ^ (B*m)) / (B : ℂ)^K := by sorry
end OMA.S_mo_368095
