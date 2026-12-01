import Mathlib

/-!
The Euler–Maruyama algebra in the question is exact at each step: eliminating
y from the x update gives the displayed quadratic increment formula for y.
Here a denotes √h times the sampled noise. This does not assert a stochastic
limit or a closed SDE for y.

Source: https://mathoverflow.net/questions/232727
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_232727

theorem main : ∀ (h x y a dx : ℝ), h ≠ 0 → x ≠ 0 →
    dx = -h*x*y + a*x^2 →
    y = -dx/(h*x) + a*x/h ∧
    -2*h*y^2 + 2*a*x*y = -2*dx^2/(h*x^2) + 2*a*dx/h := by sorry

end OMA.S_mo_232727