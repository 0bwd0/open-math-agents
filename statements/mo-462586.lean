import Mathlib

/-! # Sufficient condition for a probability distribution on ℤ/pℤ to admit a convolution square root
https://mathoverflow.net/questions/462586
-/
namespace OMA.S_mo_462586

def IsProb {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1

noncomputable def conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  ∑ y, f y * g (x-y)

/-- Choose one of the two scalar square roots at each frequency. The inverse transform must be real and nonnegative; the zero mode is fixed to one. -/
theorem main : ∀ (p : ℕ) [NeZero p], 2 ≤ p → ∀ Q : ZMod p → ℝ, IsProb Q →
    ((∃ D, IsProb D ∧ conv D D = Q) ↔
      ∃ r : ZMod p → ℂ, r 0 = 1 ∧
        (∀ k, r k ^ 2 = ZMod.dft (fun x => (Q x : ℂ)) k) ∧
        ∀ x, (ZMod.dft.symm r x).im = 0 ∧ 0 ≤ (ZMod.dft.symm r x).re) := by
  sorry

end OMA.S_mo_462586
