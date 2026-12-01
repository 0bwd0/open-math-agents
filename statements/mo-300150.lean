import Mathlib
/-! # Distance to edge of Voronoi diagram
https://mathoverflow.net/questions/300150

The empty tie list gives a closed cell; a tie with another site gives their
closed common face. Compute distances via a finite Gram-matrix quadratic
program. Feasibility distinguishes empty faces (which are to be skipped when
taking the minimum over faces of the diagram).
-/
namespace OMA.S_mo_300150
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def face (p : Fin n → E) (i : Fin n) (ties : Finset (Fin n)) : Set E :=
  {y | (∀ j, dist y (p i) ≤ dist y (p j)) ∧ ∀ j ∈ ties, dist y (p i) = dist y (p j)}

def feasible (G : Fin n → Fin n → ℝ) (i : Fin n) (ties : Finset (Fin n)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : Fin n → ℝ,
    (∑ k, ∑ l, c k * c l * G k l) ≤ r^2 ∧
    (∀ j, G i i - 2 * (∑ k, c k * G k i) ≤ G j j - 2 * (∑ k, c k * G k j)) ∧
    ∀ j ∈ ties, G i i - 2 * (∑ k, c k * G k i) = G j j - 2 * (∑ k, c k * G k j)

theorem main : ∀ (E : Type*) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (n : ℕ) (p : Fin n → E) (_hp : Function.Injective p) (x : E) (i : Fin n) (ties : Finset (Fin n)),
  let G := fun k l => inner ℝ (p k - x) (p l - x)
  (∀ r, (∃ y ∈ face p i ties, dist x y ≤ r) ↔ feasible G i ties r) ∧
  Metric.infDist x (face p i ties) = sInf {r | feasible G i ties r} := by sorry
end OMA.S_mo_300150
