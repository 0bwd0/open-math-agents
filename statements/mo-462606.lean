import Mathlib

/-!
# Tensorization failure for the squared log-Sobolev inequality on the hypercube

Source: https://mathoverflow.net/questions/462606
Credit: @thechendev-tech

On the discrete probability space Bool (representing {-1, 1} with uniform probabilities {1/2, 1/2}),
define the L2 inner product ⟨f, g⟩ = (1 / 2^n) * ∑ x, f x * g x on (Fin n → Bool) → ℝ,
and the tensor-sum operator (B_1' + ... + B_n') F x = ∑ i, (B i (fun b => F (Function.update x i b))) (x i).
The question asks whether, if each self-adjoint positive semidefinite operator B i on Bool → ℝ
killing constants satisfies the squared log-Sobolev inequality
  E[f^2 * (log (f / ‖f‖_2))^2] ≤ ⟨B i f, f⟩
for all positive f : Bool → ℝ, then B_1' + ... + B_n' satisfies the same inequality on (Fin n → Bool) → ℝ.
-/

namespace OMA.S_mo_462606

/-- Uniform expectation on (Fin n → Bool). -/
noncomputable def expect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n

/-- Uniform expectation on Bool. -/
noncomputable def expect1 (f : Bool → ℝ) : ℝ :=
  (f false + f true) / 2

/-- L2 norm on Bool with uniform probability measure. -/
noncomputable def l2Norm1 (f : Bool → ℝ) : ℝ :=
  Real.sqrt (expect1 (fun b => (f b) ^ 2))

/-- L2 norm on (Fin n → Bool) with uniform probability measure. -/
noncomputable def l2Norm {n : ℕ} (F : (Fin n → Bool) → ℝ) : ℝ :=
  Real.sqrt (expect (fun x => (F x) ^ 2))

/-- Tensor-sum operator B_1 + ... + B_n acting on coordinate slices of (Fin n → Bool) → ℝ. -/
noncomputable def tensorSum {n : ℕ} (B : Fin n → ((Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)))
    (F : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, B i (fun b => F (Function.update x i b)) (x i)

theorem main :
    ∀ (n : ℕ) (B : Fin n → ((Bool → ℝ) →ₗ[ℝ] (Bool → ℝ))),
      (∀ i, B i (fun _ => 1) = 0) →
      (∀ i f g, expect1 (fun b => B i f b * g b) = expect1 (fun b => f b * B i g b)) →
      (∀ i f, 0 ≤ expect1 (fun b => B i f b * f b)) →
      (∀ i (f : Bool → ℝ), (∀ b, 0 < f b) →
        expect1 (fun b => (f b) ^ 2 * (Real.log (f b / l2Norm1 f)) ^ 2) ≤
          expect1 (fun b => B i f b * f b)) →
      ∀ (F : (Fin n → Bool) → ℝ), (∀ x, 0 < F x) →
        expect (fun x => (F x) ^ 2 * (Real.log (F x / l2Norm F)) ^ 2) ≤
          expect (fun x => tensorSum B F x * F x) := by
  sorry

end OMA.S_mo_462606
