import Mathlib

/-! # Missing mass estimate
https://mathoverflow.net/questions/60418 -/
namespace OMA.S_mo_60418

/-- Missing mass of an ordered sample. -/
noncomputable def missing {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
    (p : S → ℝ) (x : Fin n → S) : ℝ :=
  ∑ a, if (∃ j, x j = a) then 0 else p a

/-- Strict upper tail, using the product probabilities of iid tuples. -/
noncomputable def tail {S : Type} [Fintype S] [DecidableEq S] (p : S → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ x : Fin n → S, if t < missing p x then ∏ j, p (x j) else 0

theorem main : ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (p : S → ℝ), (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
    ∀ n : ℕ, 0 < n → ∀ t : ℝ, tail p n t ≤ tail (fun _ : S => (Fintype.card S : ℝ)⁻¹) n t := by sorry
end OMA.S_mo_60418
