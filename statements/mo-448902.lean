import Mathlib
/-! # Powers of Krasner analytic elements
https://mathoverflow.net/questions/448902
-/
namespace OMA.S_mo_448902
open BoundedContinuousFunction
variable {K : Type*} [NormedField K]
/-- Bounded rational restrictions without poles on D. -/
def rational (D : Set K) : Set (D →ᵇ K) := {g | ∃ p q : Polynomial K, ∀ x : D, q.eval x.val ≠ 0 ∧ g x = p.eval x.val / q.eval x.val}
/-- The Krasner algebra H(D): uniform closure of the bounded rational restrictions. -/
def krasner (D : Set K) := closure (rational D)
theorem main : ∀ (K : Type*) [NormedField K] [IsUltrametricDist K] (D : Set K) (f : D →ᵇ K), f ∈ krasner D → ∀ n : ℕ, 0 < n → f ^ n ∈ krasner D := by sorry
end OMA.S_mo_448902
