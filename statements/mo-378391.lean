import Mathlib
/-! # Least amount of pairwise distances needed to determine point positions
https://mathoverflow.net/questions/378391

We ask whether the minimum number in dimension `n` (in particular in the plane) is the degrees-of-freedom count. Determination is up to congruence, i.e. equality of the entire labeled distance matrix. We even allow the measured pairs to be chosen for the particular configuration.
-/
namespace OMA.S_mo_378391
abbrev Pt (n : ℕ) := Fin n → ℝ
def sq {n : ℕ} (x y : Pt n) := ∑ i, (x i - y i)^2
def determines {n k : ℕ} (p : Fin k → Pt n) (E : Finset (Fin k × Fin k)) :=
  ∀ q : Fin k → Pt n, Function.Injective q → (∀ e ∈ E, sq (p e.1) (p e.2) = sq (q e.1) (q e.2)) → ∀ i j, sq (p i) (p j) = sq (q i) (q j)
theorem main : ∀ n k : ℕ, 0 < n → n+1 ≤ k → ∀ p : Fin k → Pt n, Function.Injective p →
 IsLeast {m : ℕ | ∃ E : Finset (Fin k × Fin k), (∀ e ∈ E, e.1 < e.2) ∧ E.card = m ∧ determines p E} (n*k - n*(n+1)/2) := by sorry
end OMA.S_mo_378391
