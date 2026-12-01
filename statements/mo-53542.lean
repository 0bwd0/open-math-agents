import Mathlib
/-! # ε-nets with respect to the cut norm
https://mathoverflow.net/questions/53542 -/
namespace OMA.S_mo_53542
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
def Close {n} (e : ℝ) (A B : Mat n) := ∀ I J : Finset (Fin n), |∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)| ≤ e
def Net {n} (e : ℝ) (S : Finset (Mat n)) := (∀ B ∈ S, ∀ i j, 0 ≤ B i j) ∧ ∀ A : Mat n, (∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) → ∃ B ∈ S, Close e A B
/-- A grid upper bound and a separated-grid lower bound for covering numbers. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ e : ℝ, 0 < e →
 (∀ q : ℕ, 0 < q → (n:ℝ)^2 ≤ e*q → ∃ S, Net (n:=n) e S ∧ S.card ≤ (q+1)^(n*n)) ∧
 (∀ m : ℕ, 0 < m → 2*e*m < 1 → ∀ S, Net (n:=n) e S → (m+1)^(n*n) ≤ S.card) := by sorry
end OMA.S_mo_53542
