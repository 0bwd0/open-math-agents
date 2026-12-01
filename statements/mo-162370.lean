import Mathlib

/-!
# General continuous solutions of the Babbage equation
https://mathoverflow.net/questions/162370

A universal geometric parametrization: take a shift-invariant copy of Euclidean
space inside its k-fold Cartesian power, and transport the cyclic coordinate
shift on this copy back by any parametrizing homeomorphism.
-/
namespace OMA.S_mo_162370

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def shift {n k : ℕ} (v : ZMod k → Space n) : ZMod k → Space n := fun i => v (i + 1)

theorem main : ∀ (n k : ℕ), 2 ≤ n → 0 < k → ∀ f : Space n → Space n,
    (Continuous f ∧ ∀ x, f^[k] x = x) ↔
      ∃ (S : Set (ZMod k → Space n)) (h : Set.MapsTo shift S S)
        (e : Space n ≃ₜ S), ∀ x, f x = e.symm ⟨shift (e x).val, h (e x).property⟩ := by sorry

end OMA.S_mo_162370
