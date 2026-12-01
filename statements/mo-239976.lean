import Mathlib
/-! # Algorithm for checking linear independence of algebraic numbers
https://mathoverflow.net/questions/239976

Search over common univariate representations. Compatibility of the intervals is a
univariate real root isolation test; independence of the reduced polynomials is
column independence of their finite rational coefficient arrays.
-/
namespace OMA.S_mo_239976
open Polynomial
structure Rep (n : ℕ) where
  p : ℚ[X]
  q : Fin n → ℚ[X]

def Rep.Valid {n : ℕ} (r : Rep n) (f : Fin n → ℚ[X]) (l u : Fin n → ℚ) : Prop :=
  r.p.Monic ∧ Irreducible r.p ∧ (∀ i, r.p ∣ (f i).comp (r.q i)) ∧
  ∃ t : ℝ, aeval t r.p = 0 ∧ ∀ i, aeval t (r.q i) ∈ Set.Ioo (l i : ℝ) (u i : ℝ)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (f : Fin n → ℚ[X]) (l u : Fin n → ℚ) (a : Fin n → ℝ),
    (∀ i, Irreducible (f i)) → (∀ i, ∀ x : ℝ, (aeval x (f i) = 0 ∧ x ∈ Set.Ioo (l i : ℝ) (u i : ℝ)) ↔ x = a i) →
    (∃ r : Rep n, r.Valid f l u) ∧ ∀ r : Rep n, r.Valid f l u →
      (LinearIndependent ℚ a ↔ LinearIndependent ℚ (fun i => r.q i %ₘ r.p)) := by sorry
end OMA.S_mo_239976
