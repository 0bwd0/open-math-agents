import Mathlib

/-! # Taut string algorithm and TV-minimization equivalence
Source: https://mathoverflow.net/questions/382140

There are `n+1` observations. Paths are indexed by natural numbers; only their values at `0,…,n+1` are used. A path starting at zero corresponds to the vector of its increments.
-/
namespace OMA.S_mo_382140

def inc {n : ℕ} (s : ℕ → ℝ) (i : Fin (n+1)) := s (i.val+1) - s i.val

def energy {n : ℕ} (y x : Fin (n+1) → ℝ) (lam : ℝ) :=
  (∑ i, (y i - x i)^2) + lam * ∑ i : Fin n, |x i.succ - x i.castSucc|

def tube {n : ℕ} (y : Fin (n+1) → ℝ) (lam : ℝ) (s : ℕ → ℝ) : Prop :=
  s 0 = 0 ∧ s (n+1) = ∑ i, y i ∧ ∀ k ≤ n+1, |s k - ∑ i, (if i.val < k then y i else 0)| ≤ lam

noncomputable def length (n : ℕ) (s : ℕ → ℝ) :=
  ∑ i : Fin (n+1), Real.sqrt (1 + (inc s i)^2)

theorem main : ∀ (n : ℕ) (y : Fin (n+1) → ℝ) (lam : ℝ), 0 < lam → ∀ s : ℕ → ℝ, s 0 = 0 →
  ((∀ x, energy y (inc s) lam ≤ energy y x lam) ↔
    (tube y lam s ∧ ∀ t, tube y lam t → length n s ≤ length n t)) := by sorry
end OMA.S_mo_382140
