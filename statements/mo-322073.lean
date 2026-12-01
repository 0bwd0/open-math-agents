import Mathlib

namespace OMA.S_mo_322073

/-- Source: https://mathoverflow.net/questions/322073
An explicit integer-exponent version of the spacing consequence in the
question: if q₀≥2 and qᵢ₊₁≥qᵢ^C with C≥2, then qₙ≥2^(C^n). In
particular, an index n contributing qₙ≤N must satisfy 2^(C^n)≤N. The theorem
assumes the spacing hypothesis; exceptional characters and a sharper
unconditional conductor bound are not formalized. -/
theorem main : ∀ (C : ℕ) (q : ℕ → ℕ), 2 ≤ C → 2 ≤ q 0 →
    (∀ i, q i ^ C ≤ q (i+1)) →
    (∀ n, 2 ^ (C^n) ≤ q n) ∧
    (∀ n N, q n ≤ N → 2 ^ (C^n) ≤ N) := by
  sorry

end OMA.S_mo_322073