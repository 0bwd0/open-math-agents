import Mathlib
/-! # Bounding the distance between two matrix power sequences
https://mathoverflow.net/questions/281713 -/
namespace OMA.S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def part {n} (A : M n) (t : ℕ) := ∑ i ∈ Finset.range (t+1), A^i
def full {n} (A : M n) := ∑' i : ℕ, A^i
def gamma {n} (X Y : M n) := sInf {c : ℝ | 1 ≤ c ∧ X ≤ c • Y}
theorem main : ∀ (n : ℕ) [NeZero n] (A B : M n) (ε r : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ ε → ε < 1 → (1-ε) • (1-B) ≤ 1-A → 1-A ≤ (1+ε) • (1-B) → ‖A‖ ≤ r → ‖B‖ ≤ r → r < 1 → ∀ t, |gamma (part A t) (part B t) - gamma (full A) (full B)| ≤ r^(t+1) / (1-r)^2 := by sorry
end
end OMA.S_mo_281713
