import Mathlib
/-!
# Four telescope directions from a regular tetrahedron
The four vectors (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1),
scaled by 1/√3, are vertices of a regular tetrahedron on the unit sphere.
For every unit viewing direction, one of these telescopes has cosine at
least 1/3. The statement uses the unscaled vectors and s=√3.
Source: https://mathoverflow.net/questions/89392
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_89392

theorem main : ∀ x y z s : ℝ, x^2+y^2+z^2 = 1 → 0 < s → s^2 = 3 →
  s/3 ≤ x+y+z ∨ s/3 ≤ x-y-z ∨ s/3 ≤ -x+y-z ∨ s/3 ≤ -x-y+z := by sorry
end OMA.S_mo_89392