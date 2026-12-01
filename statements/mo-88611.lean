import Mathlib

namespace OMA.S_mo_88611

/-- https://mathoverflow.net/questions/88611
With the displayed formula interpreted pointwise, even the constant kernel
G(x,u)=1 cannot have the requested decomposition: at x=0 the inner
integral is zero, whereas G applied to the constant-one function is one.
This endpoint argument alone does not address equality almost everywhere. -/
theorem main : ¬ ∃ L R : ℝ → ℝ → ℝ,
    ∀ (x : ℝ) (f : ℝ → ℝ),
      (∫ u in (0:ℝ)..1, (1:ℝ) * f u) =
      ∫ u in x..1, L x u * (∫ v in (0:ℝ)..x, R u v * f v) := by
  sorry

end OMA.S_mo_88611