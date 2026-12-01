import Mathlib

open Set

namespace OMA.S_mo_373754

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def dot {d : ℕ} (a : Fin d → ℝ) (x : Point d) : ℝ :=
  ∑ i, a i * x i

/-- The vertex labels of a face, cut out by a supporting linear functional. -/
def face {d : ℕ} {V : Type*} (p : V → Point d) (A : Set V) : Prop :=
  ∃ (a : Fin d → ℝ) (c : ℝ), (∀ v, dot a (p v) ≤ c) ∧
    ∀ v, v ∈ A ↔ dot a (p v) = c

def polytope {d : ℕ} {V : Type*} (p : V → Point d) : Set (Point d) :=
  convexHull ℝ (range p)

/-- A zonotope is a translate of a finite sum of centered line segments. -/
def zonotope {d : ℕ} (P : Set (Point d)) : Prop :=
  ∃ (m : ℕ) (center : Point d) (direction : Fin m → Point d),
    P = {x | ∃ a : Fin m → ℝ, (∀ i, |a i| ≤ 1) ∧
      x = center + ∑ i, a i • direction i}

/--
https://mathoverflow.net/questions/373754

Are there flexible polytopes other than polygons and zonotopes? A polytope
is the convex hull of finitely many labelled vertices. Flexibility is a
continuous motion of those vertices with the same face incidences and edge
lengths throughout, and with noncongruent endpoints. The dimension is at
least three, and the initial vertices affinely span the ambient space.
Zonotopes are finite Minkowski sums of segments, written in centered form.

M. Winter answered the question on MathOverflow with flexible nonzonotopes
built as Minkowski sums.
Credit: @mjkang-estrella
-/
theorem main :
    ∃ (d : ℕ) (V : Type) (p : unitInterval → V → Point d),
      3 ≤ d ∧ Finite V ∧ affineSpan ℝ (range (p 0)) = ⊤ ∧
      (∀ v, Continuous fun t => p t v) ∧
      (∀ t, Function.Injective (p t) ∧ ∀ v, face (p t) {v}) ∧
      (∀ t A, face (p t) A ↔ face (p 0) A) ∧
      (∀ t v w, v ≠ w → face (p 0) {v, w} →
        dist (p t v) (p t w) = dist (p 0 v) (p 0 w)) ∧
      ¬ zonotope (polytope (p 0)) ∧
      (∀ e : Point d ≃ᵢ Point d, e '' polytope (p 0) ≠ polytope (p 1)) := by
  sorry

end OMA.S_mo_373754
