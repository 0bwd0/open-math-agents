import Mathlib
/-! # Resultant of two special trinomials
https://mathoverflow.net/questions/269891 -/
namespace OMA.S_mo_269891
open Polynomial
noncomputable def tri (a b : ℕ) : ℚ[X] := X^a-X^b-1
/-- Remainder of a power, reducing by the trinomial relation. -/
noncomputable def red (i j : ℕ) (h : j < i) (k : ℕ) : ℚ[X] :=
  if hk : k < i then X^k else
    red i j h (k-i+j) + red i j h (k-i)
termination_by k
decreasing_by all_goals omega
/-- Scalar Euclidean recursion over the rationals. -/
noncomputable def value (p q : ℚ[X]) : ℚ :=
  if q = 0 then 0 ^ p.natDegree else if q.natDegree = 0 then q.leadingCoeff ^ p.natDegree else
  let r := p % q
  (-1)^(p.natDegree*q.natDegree) * q.leadingCoeff^(p.natDegree-r.natDegree) * value q r
termination_by q.natDegree
decreasing_by exact natDegree_mod_lt _ (by assumption)
theorem main : ∀ n s i j : ℕ, ∀ hs : s < n, ∀ h : j < i,
  (tri n s).resultant (tri i j) = if i ≤ n then (-1)^(n*i) * value (tri i j) (red i j h n - red i j h s - 1) else value (tri n s) (red n s hs i - red n s hs j - 1) := by sorry
end OMA.S_mo_269891
