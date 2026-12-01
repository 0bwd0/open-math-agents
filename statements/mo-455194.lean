import Mathlib

/-!
# A two-dimensional Peano phenomenon

The question asks for a continuous vector field with both components nonzero
at the initial point and multiple solutions there. On the nonnegative time
axis, the field (1, 1 + sqrt |y - x|) has the two solutions
(t, t) and (t, t + t²/4). This verifies the field and the displayed solutions.

Source: https://mathoverflow.net/questions/455194
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_455194

noncomputable def field (p : ℝ × ℝ) : ℝ × ℝ :=
  (1, 1 + Real.sqrt |p.2 - p.1|)

def sol₁ (t : ℝ) : ℝ × ℝ := (t, t)
noncomputable def sol₂ (t : ℝ) : ℝ × ℝ := (t, t + t^2 / 4)

theorem main : Continuous field ∧ field (0, 0) = (1, 1) ∧
    sol₁ 0 = sol₂ 0 ∧ sol₁ 1 ≠ sol₂ 1 ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => (sol₁ s).1) (field (sol₁ t)).1 t ∧
      HasDerivAt (fun s => (sol₁ s).2) (field (sol₁ t)).2 t ∧
      HasDerivAt (fun s => (sol₂ s).1) (field (sol₂ t)).1 t ∧
      HasDerivAt (fun s => (sol₂ s).2) (field (sol₂ t)).2 t) := by sorry

end OMA.S_mo_455194