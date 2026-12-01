import Mathlib

/-!
# Intersecting the Fourier supports for the circle-convolution ideals

Under convolution, the Fourier coefficients of z^n - 1 are -1 at 0,
1 at n, and 0 elsewhere. In the algebra of all complex sequences with
pointwise multiplication, the intersection of the principal ideals
for n >= 1 consists exactly of sequences supported at 0. This is the
frequency calculation behind the question; we do not formalize L1,
closure of its ideals, or the quotient's character space.

Source: https://mathoverflow.net/questions/419658
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_419658

def coeff (n : ℕ) (k : ℤ) : ℂ := if k = 0 then -1 else if k = n then 1 else 0

theorem main : ∀ f : ℤ → ℂ,
    (∀ n : ℕ, 1 ≤ n → ∃ g : ℤ → ℂ, ∀ k, f k = coeff n k * g k) ↔
    (∀ k : ℤ, k ≠ 0 → f k = 0) := by sorry

end OMA.S_mo_419658