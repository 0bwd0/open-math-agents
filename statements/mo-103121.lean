import Mathlib
/-! # Generalizations of the interplay between Cauchy–Riemann equations and complex-linearity
https://mathoverflow.net/questions/103121

For a unital associative normed real algebra with a finite real basis, use a right coefficient for the first-order expansion (left-module convention). The basis-product identities are the generalized CR equations in column form.
-/
namespace OMA.S_mo_103121
open Filter Topology Asymptotics

theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    (b : Module.Basis (Fin n) ℝ A) (f : A → A) (x : A) (T : A →L[ℝ] A), HasFDerivAt f T x →
    ((∀ i j, T (b i * b j) = b i * T (b j)) ↔
      (∀ v w : A, T (v * w) = v * T w)) ∧
    ((∀ v w : A, T (v * w) = v * T w) ↔
      ∃ a : A, (fun y => f y - f x - (y - x) * a) =o[𝓝 x] (fun y => y - x)) := by sorry
end OMA.S_mo_103121
