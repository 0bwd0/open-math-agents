import Mathlib

/-! # Stationary Distribution for Markov-like system?
https://mathoverflow.net/questions/161089

Counterexample family: nodes 1 and 2 communicate with weight a and both feed
node 3 with weight b. The full nonnegative stationary set is the third axis.
-/
namespace OMA.S_mo_161089

noncomputable def A (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a, b; a, 0, b; 0, 0, 0]

noncomputable def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

def Stationary (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∀ i, p i * (Matrix.vecMul p B i) = Matrix.vecMul p M i

theorem main : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) →
    (Stationary (A a b) p ↔ p 0 = 0 ∧ p 1 = 0) := by sorry

end OMA.S_mo_161089
