import Mathlib

/-!
# Flatness constant in dimension 3 (Codenotti–Santos conjecture)

Source: G. Codenotti and F. Santos, *Hollow polytopes of large width*, Proc. Amer. Math. Soc.
148 (2020), 835–850, https://doi.org/10.1090/proc/14721 (arXiv:1812.00916), Conjecture 1.2:
"The tetrahedron in Theorem 1.1 is the convex 3-body of largest width; that is,
`w_c(3) = 2 + √2`." Still open: G. Averkov, G. Codenotti, A. Macchia, F. Santos, *A local
maximizer for lattice width of 3-dimensional hollow bodies*, Discrete Appl. Math. 298 (2021),
129–142, prove that the tetrahedron is a strict local maximizer and that `Flt(3) < 3.972`;
T. Tao et al., optimization constants repository, entry 73a (November 2026), lists
`2 + √2 ≤ Flt(3) < 3.972` with the exact value open. The only known exact flatness constant is
`Flt(2) = 1 + 2/√3` (Hurkens 1990).

A convex body `K ⊂ ℝ³` is hollow (lattice-free) if no point of `ℤ³` lies in its interior. Its
lattice width is `w(K) = min_{u ∈ ℤ³ \ {0}} (max_{x ∈ K} u·x − min_{x ∈ K} u·x)`. Codenotti and
Santos exhibited a hollow tetrahedron of width `2 + √2` and conjectured that every hollow convex
body in `ℝ³` has lattice width at most `2 + √2`.

Modelling choices:
* `ℝ³` is `Fin 3 → ℝ` (its product topology is the Euclidean one, so `interior` is the usual
  interior), and `ℤ³` is the image of `Fin 3 → ℤ`.
* A convex body is a compact convex set with nonempty interior.
* `w(K) ≤ 2 + √2` is stated as: some nonzero integer direction `u` has
  `u·x − u·y ≤ 2 + √2` for all `x, y ∈ K`. This is equivalent, because the minimum over `u`
  in the definition of the width is attained (only finitely many `u` give width below any
  bound for a body with nonempty interior).
-/

namespace OMA.S_flatness_constant_dimension_three

/-- `K ⊆ ℝ³` is a hollow convex body: compact, convex, with nonempty interior containing no
point of `ℤ³`. -/
def IsHollowConvexBody (K : Set (Fin 3 → ℝ)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K

/-- Codenotti–Santos: every hollow convex body in `ℝ³` has lattice width at most `2 + √2`. -/
theorem main : ∀ K : Set (Fin 3 → ℝ), IsHollowConvexBody K →
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ ∀ x ∈ K, ∀ y ∈ K,
      ∑ i, (u i : ℝ) * x i - ∑ i, (u i : ℝ) * y i ≤ 2 + Real.sqrt 2 := by
  sorry

end OMA.S_flatness_constant_dimension_three
