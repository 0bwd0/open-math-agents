import Mathlib

/-! # The class of bounded uniformly continuous functions in viscosity solution theory
Source: https://mathoverflow.net/questions/163381

For the given solution u(x,t)=t, compare BUC on every finite time strip with BUC on the whole half-cylinder.
-/
namespace OMA.S_mo_163381

abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n) × Set.Ici (0 : ℝ)

def profile {n : ℕ} (p : Domain n) : ℝ := p.2.1

def IsBUCOn {X : Type*} [UniformSpace X] (f : X → ℝ) (s : Set X) : Prop :=
  (∃ C : ℝ, ∀ p ∈ s, ‖f p‖ ≤ C) ∧ UniformContinuousOn f s

theorem main : ∀ n : ℕ, 0 < n → UniformContinuous (@profile n) ∧
    (∀ T : ℝ, 0 ≤ T → IsBUCOn (@profile n) {p | p.2.1 ≤ T}) ∧
    ¬ IsBUCOn (@profile n) Set.univ := by sorry

end OMA.S_mo_163381
