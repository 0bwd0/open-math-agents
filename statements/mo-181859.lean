import Mathlib
/-! # RKHS norm and posterior of Gaussian process
https://mathoverflow.net/questions/181859 -/
namespace OMA.S_mo_181859
universe u v
noncomputable def post {X : Type u} {T : ℕ} (k : X → X → ℝ) (x : Fin T → X) (σ : ℝ) (a b : X) : ℝ :=
  let K : Matrix (Fin T) (Fin T) ℝ := fun i j => k (x i) (x j)
  k a b - dotProduct (fun i => k (x i) a) ((K + σ^2 • 1)⁻¹.mulVec (fun i => k (x i) b))
/-- Construct a Hilbert function space with the posterior reproducing kernel, specifying its function range and squared norm. -/
theorem main : ∀ {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H →ₗ[ℝ] (X → ℝ)) (s : X → H) (k : X → X → ℝ), Function.Injective e →
    (∀ f a, e f a = inner ℝ (s a) f) → (∀ a b, e (s b) a = k a b) →
    ∀ {T : ℕ} (x : Fin T → X) (σ : ℝ), 0 < σ →
    ∃ (P : Type v) (_ : NormedAddCommGroup P) (_ : InnerProductSpace ℝ P) (_ : CompleteSpace P)
      (d : P →ₗ[ℝ] (X → ℝ)) (r : X → P), Function.Injective d ∧
      (∀ f a, d f a = inner ℝ (r a) f) ∧ (∀ a b, d (r b) a = post k x σ a b) ∧
      Set.range d = Set.range e ∧ ∀ (f : P) (g : H), d f = e g →
        ‖f‖^2 = ‖g‖^2 + (σ^2)⁻¹ * ∑ i, e g (x i)^2 := by sorry
end OMA.S_mo_181859
