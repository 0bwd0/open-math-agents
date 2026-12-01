import Mathlib

/-! # Topological degree mod 2 and polynomial degree
https://mathoverflow.net/questions/258767 -/
namespace OMA.S_mo_258767

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

def HasOrder {n : ℕ} (g : MvPolynomial (Fin n) ℂ) (k : ℕ) : Prop :=
  MvPolynomial.homogeneousComponent k g ≠ 0 ∧
  ∀ j < k, MvPolynomial.homogeneousComponent j g = 0

noncomputable def value {n : ℕ} (g : MvPolynomial (Fin n) ℂ) (x : E n) : ℂ :=
  MvPolynomial.eval x.ofLp g

/-- Degree via the increment of a lift to the universal cover in angle coordinates. -/
def HasDegree (f : ℝ → ℂ) (d : ℤ) : Prop := ∃ a : ℝ → ℝ, Continuous a ∧
  (∀ t, Complex.exp ((a t : ℂ) * Complex.I) = f t) ∧
  ∀ t, a (t + 2 * Real.pi) = a t + 2 * Real.pi * d

theorem main : ∀ (n : ℕ), 0 < n → ∀ (F : OpenPartialHomeomorph (E n) (E n))
    (g : MvPolynomial (Fin n) ℂ) (k : ℕ) (v : E n) (r : ℝ) (d : ℤ),
    HasOrder g k → ‖v‖ = 1 → 0 < r → F 0 = 0 →
    (∀ x, ‖x‖ ≤ r → x ∈ F.source ∧ ‖F x‖ = ‖x‖) → value g 0 = 0 →
    (∀ z : ℂ, ‖z‖ ≤ r → z ≠ 0 → value g (z • v) ≠ 0 ∧ value g (F (z • v)) ≠ 0) →
    HasDegree (fun t => let w := value g (F (circleMap 0 r t • v)); w / (‖w‖ : ℂ)) d →
    Int.ModEq 2 d (k : ℤ) := by sorry

end OMA.S_mo_258767
