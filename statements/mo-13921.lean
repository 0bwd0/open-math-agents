import Mathlib

/-!
https://mathoverflow.net/questions/13921

Give a lower bound on approximation in the integral norm by m translates of
the standard normal density with arbitrary real coefficients and centers.
The normalized Fourier sample divides the Fourier integral by the transform
of the standard normal. The first bound uses only finitely many samples of
the target, so it also applies to convolutions with smooth mixing functions.
The second gives a positive explicit bound for the example in the question,
the convolution of two standard normal densities, which has variance two.
The MathOverflow discussion clarifies the question but provides no lower bound.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_13921

open MeasureTheory ProbabilityTheory Set

noncomputable def phase (w x : ℝ) := Complex.exp (((w*x:ℝ):ℂ) * Complex.I)

noncomputable def sample (f : ℝ → ℝ) (w : ℝ) : ℂ :=
  (Real.exp (w^2/2):ℂ) * ∫ x, f x • phase w x

noncomputable def mixture {m : ℕ} (a b : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * gaussianPDFReal (b i) 1 x

noncomputable def error {m : ℕ} (f : ℝ → ℝ) (a b : Fin m → ℝ) : ℝ :=
  ∫ x, |f x-mixture a b x|

theorem main :
    (∀ (m : ℕ) (f : ℝ → ℝ), Integrable f → ∀ s t B : ℝ, 0 ≤ B →
      (∀ i j : Fin (m+1), i ≠ j → ‖sample f (s+((i.val:ℝ)-j.val)*t)‖ ≤ B) →
      ∀ a b : Fin m → ℝ, ‖sample f s‖ ≤ m*B +
        (m+1)*Real.exp ((|s|+m*|t|)^2/2)*error f a b) ∧
    (∀ (m : ℕ) (a b : Fin m → ℝ),
      1 / ((2*((m:ℝ)+1))^(m^2+1)) ≤ error (gaussianPDFReal 0 2) a b) := by
  sorry

end OMA.S_mo_13921
