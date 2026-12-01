import Mathlib

/-!
# A symmetric non-coplanar square example

For the square with vertices (-1,-1),(1,-1),(1,1),(-1,1), take vertex
heights 1,-1,1,-1 and choose the center as the interior point. The four
lifted vertices are not coplanar. If the center height is t, the total area
of the four triangular faces is 4√(2+t²), uniquely minimized at t=0.
We use the standard half-cross-product formula for each triangle's area.

Source: https://mathoverflow.net/questions/215848
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_215848

def crossSq (u v w : Fin 3 → ℝ) : ℝ :=
  (((v 1-u 1)*(w 2-u 2)-(v 2-u 2)*(w 1-u 1))^2 +
    ((v 2-u 2)*(w 0-u 0)-(v 0-u 0)*(w 2-u 2))^2 +
    ((v 0-u 0)*(w 1-u 1)-(v 1-u 1)*(w 0-u 0))^2)

noncomputable def area (u v w : Fin 3 → ℝ) : ℝ := Real.sqrt (crossSq u v w)/2

def v0 : Fin 3 → ℝ := ![-1,-1,1]
def v1 : Fin 3 → ℝ := ![1,-1,-1]
def v2 : Fin 3 → ℝ := ![1,1,1]
def v3 : Fin 3 → ℝ := ![-1,1,-1]
def middle (t : ℝ) : Fin 3 → ℝ := ![0,0,t]
noncomputable def total (t : ℝ) : ℝ :=
  area v0 v1 (middle t) + area v1 v2 (middle t) +
    area v2 v3 (middle t) + area v3 v0 (middle t)

theorem main : (v0 2+v2 2 ≠ v1 2+v3 2) ∧
    (∀ t, total t = 4*Real.sqrt (2+t^2)) ∧
    (∀ t, total 0 ≤ total t ∧ (total t = total 0 ↔ t=0)) := by sorry

end OMA.S_mo_215848