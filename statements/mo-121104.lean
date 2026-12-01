import Mathlib

/-! # How many curves in a family possess a rational point?
https://mathoverflow.net/questions/121104

Counterexample test on the integral affine Pell conic u²−2v²=1, with the proper
binary-sextic double cover w²=(u+1)(z⁶+2t⁶) of the projective line. The generic
binary sextic is squarefree of degree six, hence has smooth model of genus two.
Normal forms in the coordinate ring are A(u)+v B(u). Height is the ordinary
affine box height (on this conic |v| ≤ |u|).
-/
namespace OMA.S_mo_121104

def onBase (p : ℤ × ℤ) : Prop := p.1^2 - 2*p.2^2 = 1

def soluble (p : ℤ × ℤ) : Prop := ∃ z t w : ℚ, (z ≠ 0 ∨ t ≠ 0) ∧
  w^2 = ((p.1 : ℚ)+1)*(z^6+2*t^6)

noncomputable def box (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  let I := Finset.Icc (-(H : ℤ)) (H : ℤ)
  exact (I ×ˢ I).filter onBase

noncomputable def proportion (H : ℕ) : ℝ := by
  classical
  exact (((box H).filter soluble).card : ℝ) / (box H).card

theorem main : (∀ A B : Polynomial ℚ,
    (∀ p : ℤ × ℤ, onBase p → ¬ soluble p →
      A.eval (p.1 : ℚ) + (p.2 : ℚ) * B.eval (p.1 : ℚ) = 0) → A = 0 ∧ B = 0) →
    Filter.Tendsto proportion Filter.atTop (nhds 0) := by sorry
end OMA.S_mo_121104
