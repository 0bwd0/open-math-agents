import Mathlib

/-! # Cubic lattice representation of a solid torus knot using the surface as a boundary
https://mathoverflow.net/questions/439337

The filled rope is swept out by the closed disks perpendicular to the knot velocity
(the filling of the normal-binormal circles). For a tube without self-overlap these
are the solid knot's meridian disks. The distance test for the sweep itself does
not require a bound on curvature or reach.
-/
namespace OMA.S_mo_439337
open Set
abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def point (z : Fin 3 → ℤ) : Space := WithLp.toLp 2 (fun i => (z i : ℝ))
def filled (g v : ℝ → Space) (r : ℝ) : Set Space :=
  {x | ∃ t : ℝ, inner ℝ (x - g t) (v t) = 0 ∧ ‖x - g t‖ ≤ r}

theorem main : ∀ (g v : ℝ → Space) (P : ℝ), 0 < P → Function.Periodic g P →
    (∀ t, HasDerivAt g (v t) t) → (∀ t, v t ≠ 0) → Set.InjOn g (Ico 0 P) →
    ∀ z : Fin 3 → ℤ, ∃ t ∈ Icc 0 P,
      (∀ s ∈ Icc 0 P, ‖point z - g t‖ ≤ ‖point z - g s‖) ∧
      ∀ r : ℝ, 0 < r → (point z ∈ filled g v r ↔ ‖point z - g t‖ ≤ r) := by sorry
end OMA.S_mo_439337
