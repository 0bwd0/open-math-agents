import Mathlib
/-! # A234316: Larger parts of Goldbach partitions, in decreasing order
https://oeis.org/A234316
-/
namespace OMA.S_oeis_a234316

def large (n : ℕ) := (Finset.Icc n (2*n)).filter (fun q => q.Prime ∧ (2*n-q).Prime)
def row (n : ℕ) := (large n).sort (· ≥ ·)
/-- A045917 counts partitions by their smaller prime summand. -/
def A045917 (n : ℕ) := ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (2*n-p).Prime)).card
/-- A060308 is characterized as the greatest prime occurring in a partition. -/
def IsA060308 (n q : ℕ) := IsGreatest {r : ℕ | r.Prime ∧ ∃ p : ℕ, p.Prime ∧ r+p = 2*n} q

theorem main : (∀ n ≥ 2, (∀ h : row n ≠ [], IsA060308 n ((row n).head h)) ∧ (row n).length = A045917 n) ∧ ((∀ n ≥ 2, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*n) → ∀ n ≥ 2, 1 ≤ (row n).length) := by sorry
end OMA.S_oeis_a234316
