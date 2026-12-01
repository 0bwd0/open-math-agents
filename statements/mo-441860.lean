import Mathlib
/-! # Function on Z/p^k Z with small Fourier transform?
https://mathoverflow.net/questions/441860

Binary Rudin–Shapiro blocks: the Boolean flag selects the companion block.
-/
namespace OMA.S_mo_441860

def block : ℕ → Bool → ℕ → ℤ
  | 0, _, _ => 1
  | m+1, b, j => if j < 2^m then block m false j else
      (if b then -1 else 1) * block m true (j - 2^m)

def signs (N : ℕ) (x : ZMod N) : ℤ := block (N.log2+1) false x.val

noncomputable def fourier (N : ℕ) (f : ZMod N → ℤ) (ξ : ZMod N) : ℂ :=
  ∑ j ∈ Finset.range N, (f (j : ZMod N) : ℂ) *
    (Complex.exp (((-2 * Real.pi * (ξ.val : ℝ) / N : ℝ) : ℂ) * Complex.I)) ^ j

theorem main : ∀ p k : ℕ, p.Prime → 1 < k →
    (∀ x, signs (p^k) x = 1 ∨ signs (p^k) x = -1) ∧
    ∀ ξ, ‖fourier (p^k) (signs (p^k)) ξ‖ ≤ 6 * Real.sqrt (p^k : ℕ) := by sorry
end OMA.S_mo_441860
