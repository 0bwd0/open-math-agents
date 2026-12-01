import Mathlib
/-! # Scaling of First-passage times for Random Walk on integer lattices
https://mathoverflow.net/questions/207082 -/
namespace OMA.S_mo_207082
abbrev Site (d : ℕ) := Fin d → ℤ
def move {d} (x : Site d) (i : Fin d) (s : ℤ) : Site d := fun j => x j + if j = i then s else 0
noncomputable def avg {d} (f : Site d → ℝ) (x : Site d) : ℝ := (∑ i, (f (move x i 1) + f (move x i (-1)))) / (2*d)
/-- First-step recursion for the expectation of the exit time truncated at a finite horizon. -/
noncomputable def truncated {d} (N : ℕ) : ℕ → Site d → ℝ
| 0, _ => 0
| n+1, x => if ∀ i, |x i| ≤ (N:ℤ) then 1 + avg (truncated N n) x else 0
/-- Expectation of the nonnegative exit time by monotone truncation. -/
noncomputable def meanExit (d N : ℕ) : ℝ := sSup (Set.range (fun n => truncated N n (0 : Site d)))
theorem main : ∀ d N : ℕ, 2 ≤ d → ((N:ℝ)+1)^2 / 2 ≤ meanExit d N ∧ meanExit d N ≤ d*((N:ℝ)+1)^2 := by sorry
end OMA.S_mo_207082
