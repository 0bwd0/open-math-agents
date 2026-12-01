import Mathlib

/-! # Numerically decomposing a function as a sum of non-integer powers
https://mathoverflow.net/questions/248252

Obstruction to numerical identification: even at a fixed input, an alternative
expansion can fit any finite set of exact evaluations and be uniformly within
any positive tolerance, with its first exponent a full unit lower.
-/
namespace OMA.S_mo_248252

def Expansion (f : ℝ → ℝ) (a d : ℕ → ℝ) : Prop :=
  StrictMono d ∧ (∀ n, a n ≠ 0) ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    HasSum (fun n => a n * x ^ d n) (f x)

theorem main : ∃ (f : ℝ → ℝ) (a d : ℕ → ℝ), Expansion f a d ∧
    ∀ (S : Finset ℝ), (∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1) →
    ∀ ε : ℝ, 0 < ε → ∃ (g : ℝ → ℝ) (b e : ℕ → ℝ), Expansion g b e ∧
      e 0 + 1 = d 0 ∧ (∀ x ∈ S, g x = f x) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g x - f x| < ε := by sorry

end OMA.S_mo_248252
