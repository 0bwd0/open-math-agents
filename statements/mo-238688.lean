import Mathlib

/-!
For the unit circle in the xy-plane, the squared-distance expression is
(sqrt(x²+y²)−1)²+z². At (1,0,0), its diagonal second derivatives are
2, 0, 2: the tangent direction has zero curvature and the two normal
directions have curvature 2. The distance formula itself is not proved here.

Source: https://mathoverflow.net/questions/238688
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_238688

noncomputable def F (x y z : ℝ) : ℝ := (Real.sqrt (x^2+y^2)-1)^2+z^2

theorem main :
    deriv (deriv (fun x => F x 0 0)) 1 = 2 ∧
    deriv (deriv (fun y => F 1 y 0)) 0 = 0 ∧
    deriv (deriv (fun z => F 1 0 z)) 0 = 2 := by sorry

end OMA.S_mo_238688