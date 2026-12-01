import Mathlib
/-! # Unitary with entries only on equidistant lattice points
https://mathoverflow.net/questions/418953

We use the infinite-lattice alternative and all positive integral radii.
-/
namespace OMA.S_mo_418953
abbrev Lattice := Fin 3 → ℤ
noncomputable abbrev H := lp (fun _ : Lattice => ℂ) 2
noncomputable def ket (j : Lattice) : H := lp.single 2 j 1
theorem main : ∀ c : ℕ, 0 < c → ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i j : Lattice,
    (∑ k, (i k - j k)^2) ≠ (c : ℤ)^2 → (U (ket j)) i = 0 := by sorry
end OMA.S_mo_418953
