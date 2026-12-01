import Mathlib
/-! # Bohr sets, Coin-flip sets and Roth's theorem
https://mathoverflow.net/questions/114290
-/
namespace OMA.S_mo_114290
open Filter
noncomputable def hit (A : Set ℤ) (n : ℤ) : ℝ := by classical exact if n ∈ A then 1 else 0
/-- Normalized count on [-N,N], pairing i with -1-i and leaving N unpaired. -/
noncomputable def freq (A : Set ℤ) (N : ℕ) : ℝ :=
  (hit A N + ∑ i ∈ Finset.range N, (hit A i + hit A (-1-(i:ℤ)))) / (2*(N:ℝ)+1)
def starts (A : Set ℤ) (r : ℤ) : Set ℤ := {n | n ∈ A ∧ n+r ∈ A ∧ n+2*r ∈ A}
/-- No fixed-difference asymptotic is determined by upper density, even for sets with a density. -/
theorem main : ∀ r : ℤ, 0 < r → ∃ A B : Set ℤ,
  Tendsto (freq A) atTop (nhds (1/2 : ℝ)) ∧ Tendsto (freq B) atTop (nhds (1/2 : ℝ)) ∧
  Tendsto (freq (starts A r)) atTop (nhds 0) ∧ Tendsto (freq (starts B r)) atTop (nhds (1/2 : ℝ)) := by sorry
end OMA.S_mo_114290
