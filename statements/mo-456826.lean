import Mathlib
/-! # A coupon collector-ish question
https://mathoverflow.net/questions/456826

`run` reads a finite independent draw history until the first positive tie.
`value` is a subset dynamic program; it groups all repeat draws in one transition.
-/
namespace OMA.S_mo_456826

def run {n : ℕ} (s : Finset (Fin n)) (t : ℕ) : (k : ℕ) → (Fin k → Fin n) → Option ℕ
| 0, _ => none
| k+1, w => let u := insert (w 0) s; if 2*u.card = t+1 then some u.card else run u (t+1) k (Fin.tail w)

noncomputable def value {n : ℕ} (p : Fin n → ℝ) : ℕ → Finset (Fin n) → ℕ → ℝ
| 0, _, _ => 0
| k+1, s, t => let next := fun (u : Finset (Fin n)) => if 2*u.card = t+1 then (u.card : ℝ) else value p k u (t+1); (∑ i ∈ s, p i) * next s + ∑ i ∈ sᶜ, p i * next (insert i s)

theorem main : ∀ (n : ℕ), 0 < n → ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ w : Fin (2*n) → Fin n, (run ∅ 0 (2*n) w).isSome = true) ∧ (∑ w : Fin (2*n) → Fin n, (∏ j, p (w j)) * ((run ∅ 0 (2*n) w).getD 0 : ℝ)) = value p (2*n) ∅ 0 := by sorry
end OMA.S_mo_456826
