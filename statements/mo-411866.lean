import Mathlib
/-! # Where to cut off a double sum?
https://mathoverflow.net/questions/411866

Coordinates are shifted by one to index the positive lattice. The denominator
sublevel set minimizes the sharp uniform truncation error at its term budget.
-/
namespace OMA.S_mo_411866
abbrev Pt := ℕ × ℕ
def den (p : Pt) : ℕ := (p.1+1)^2 * (p.2+1)^2 * max (p.1+1) (p.2+1)
noncomputable def w (p : Pt) : ℝ := 1 / (den p : ℝ)
def region (M : ℕ) : Finset Pt := ((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => den p ≤ M)
noncomputable def err (a : Pt → ℝ) (s : Finset Pt) : ℝ := |(∑' p, a p * w p) - ∑ p ∈ s, a p * w p|
theorem main : Summable w ∧ (∀ a : Pt → ℝ, (∀ p, |a p| ≤ 1) → Summable (fun p => a p * w p) ∧ ∀ s, err a s ≤ err (fun _ => 1) s) ∧ ∀ M : ℕ, 0 < M → ∀ s : Finset Pt, s.card ≤ (region M).card → err (fun _ => 1) (region M) ≤ err (fun _ => 1) s := by sorry
end OMA.S_mo_411866
