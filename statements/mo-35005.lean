import Mathlib

/-! # On Clenshaw's summation formula
https://mathoverflow.net/questions/35005 -/
namespace OMA.S_mo_35005

noncomputable def F (k : ℕ) : ℝ := (1/2 : ℝ)^k
noncomputable def G (k : ℕ) : ℝ := 2^k

/-- From terminal zeros, fold coefficients of orders 1 through n right to left. -/
noncomputable def backward (cs : List ℝ) : ℝ × ℝ :=
  cs.foldr (fun c p => ((5/2)*p.1 - p.2 + c, p.1)) (0,0)

/-- Only the coefficient of order m+1 is nonzero (and c₀ = 0). -/
noncomputable def coeffs (m : ℕ) : List ℝ := List.replicate m 0 ++ [1]

/-- Final combination with a single relative local error d in the last update of y₁. -/
noncomputable def output (m : ℕ) (d : ℝ) : ℝ :=
  let p := backward (coeffs m)
  ((1+d)*p.1)*F 1 - p.2*F 0

theorem main :
    (∀ k, F (k+2) = (5/2)*F (k+1) - F k ∧ G (k+2) = (5/2)*G (k+1) - G k) ∧
    (∀ m, output m 0 = F (m+1)) ∧
    ∀ u : ℝ, 0 < u → u < 1 → ∀ K : ℝ, 0 < K → ∃ m : ℕ, 0 < m ∧
      K * |F (m+1)| < |output m u - F (m+1)| := by sorry
end OMA.S_mo_35005
