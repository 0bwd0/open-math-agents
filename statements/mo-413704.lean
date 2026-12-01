import Mathlib

/-! # In what sense the discrete difference operation is almost self-adjoint?
https://mathoverflow.net/questions/413704

Identify periodic grid functions with functions on the residues. The endpoint 1
in the displayed inner product contributes a second copy of the value at 0.
-/
namespace OMA.S_mo_413704

noncomputable def gridPair (N : ℕ) [NeZero N] (f g : ZMod N → ℂ) : ℂ :=
  ((∑ x, f x * star (g x)) + f 0 * star (g 0)) / N

noncomputable def forward (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  Complex.I * N * (f (x + 1) - f x)

theorem main : ∀ (N : ℕ) [NeZero N], ∃ b : Module.Basis (ZMod N) ℂ (ZMod N → ℂ),
    (∀ k x, forward N (b k) x = (Complex.I * N * (ZMod.stdAddChar k - 1)) * b k x) ∧
    ∀ k l, gridPair N (b k) (b l) = (if k = l then 1 else 0) + 1 / (N : ℂ) := by sorry
end OMA.S_mo_413704
