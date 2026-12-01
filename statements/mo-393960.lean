import Mathlib

/-!
# Even Fourier frequencies cannot make a bump at 1
MathOverflow question 393960 asks when the uniform closure of Fourier modes
indexed by E contains arbitrarily narrow bumps. For finite linear
combinations using only even integer frequencies, we prove that the values
at 1 and -1 coincide. In particular, a normalized combination cannot be
less than ε at -1 when 0<ε≤1. This is a finite-combination obstruction;
the extension to the uniform closure is not formalized.

Source: https://mathoverflow.net/questions/393960
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_393960

theorem main : ∀ (s : Finset ℤ) (a : ℤ → ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    (∑ k ∈ s, a k*((1:ℂ)^(2*k)))=1 →
    (∑ k ∈ s, a k*((-1:ℂ)^(2*k)))=1 ∧
    ¬ ‖∑ k ∈ s, a k*((-1:ℂ)^(2*k))‖ < ε := by sorry

end OMA.S_mo_393960