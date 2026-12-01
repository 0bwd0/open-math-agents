import Mathlib
/-! # Tensor product of a representation and its dual
https://mathoverflow.net/questions/98704
-/
namespace OMA.S_mo_98704
/-- Matrix in the tensor-product coordinate basis, averaged over relabelings of slots. -/
noncomputable def avg (d k : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin (2*k) → Fin d) (Fin (2*k) → Fin d) ℂ := fun a b =>
  (∑ p : Equiv.Perm (Fin (2*k)), ∏ i : Fin (2*k), if i.val < k then U.val (a (p i)) (b (p i)) else star (U.val (a (p i)) (b (p i)))) / ((2*k).factorial : ℂ)
/-- Does the proposed symmetrization define a representation in general (a prerequisite for an irrep decomposition)? -/
theorem main : ∀ d k : ℕ, 0 < d → 0 < k → ∃ ρ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix (Fin (2*k) → Fin d) (Fin (2*k) → Fin d) ℂ, ∀ U, ρ U = avg d k U := by sorry
end OMA.S_mo_98704
