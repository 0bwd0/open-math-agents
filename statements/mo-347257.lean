import Mathlib

/-! # A fairly straightforward balls-and-urns problem
https://mathoverflow.net/questions/347257

Exact tail law via a capped occupancy recursion. In the uniform replacement model every
length-n draw history has mass 1/r^n. The stopping time exceeds n exactly when fewer
than k labels have occurred at least m times in that history.
-/
namespace OMA.S_mo_347257

abbrev State (r : ℕ) := Fin r → ℕ

def hits {r n : ℕ} (w : Fin n → Fin r) (j : Fin r) : ℕ :=
  ∑ t, if w t = j then 1 else 0

def qualified {r : ℕ} (m : ℕ) (c : State r) : ℕ :=
  (Finset.univ.filter fun j => m ≤ c j).card

def step {r : ℕ} (m : ℕ) (c : State r) (i : Fin r) : State r :=
  fun j => min m (c j + if i = j then 1 else 0)

def ways {r : ℕ} (k m : ℕ) : ℕ → State r → ℕ
  | 0, c => if qualified m c < k then 1 else 0
  | n+1, c => ∑ i, ways k m n (step m c i)

theorem main : ∀ r k m : ℕ, 0 < r → 0 < k → k ≤ r → 0 < m → ∀ n : ℕ,
    (((Finset.univ.filter fun w : Fin n → Fin r => qualified m (hits w) < k).card : ℝ) / (r : ℝ)^n) =
      (ways (r := r) k m n (fun _ => 0) : ℝ) / (r : ℝ)^n := by sorry

end OMA.S_mo_347257
