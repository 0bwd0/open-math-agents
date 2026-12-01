import Mathlib

/-! # Recurrence formula for digamma function with rational number
https://mathoverflow.net/questions/152299
-/
namespace OMA.S_mo_152299

open Complex

/-- Shift both endpoints into the domain of Euler's beta integral by whole steps.
The integers `N` and `H` may be taken arbitrarily large. -/
theorem main : ∀ (x : ℂ) (p : ℤ) (q : ℕ), 0 < q →
    let r : ℂ := (p : ℂ) / q
    (∀ k : ℕ, x ≠ -(k : ℂ)) → (∀ k : ℕ, x+r ≠ -(k : ℂ)) →
    ∀ N H : ℕ, 0 < (x+N).re → 0 < (r+H).re →
    digamma (x+r) = digamma x + (∑ k ∈ Finset.range N, (x+k)⁻¹) -
      deriv (fun z : ℂ => betaIntegral z (r+H)) (x+N) / betaIntegral (x+N) (r+H) -
      ∑ k ∈ Finset.range (N+H), (x+r+k)⁻¹ := by sorry

end OMA.S_mo_152299
