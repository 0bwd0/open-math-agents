import Mathlib
/-! # Homogeneous polynomials on projective five-space vanishing on the Veronese plane
https://mathoverflow.net/questions/220581

Forms are in monomial coefficient coordinates. `resExp` substitutes xx, yy, zz, xy, xz, yz. The coefficient of an image monomial is the sum over its fiber. -/
namespace OMA.S_mo_220581
open Finset
abbrev Mon (n d : ℕ) := {a : Fin n → Fin (d+1) // ∑ i, (a i : ℕ) = d}
def resExp {d : ℕ} (a : Mon 6 d) : ℕ × ℕ × ℕ :=
  let e := fun i => (a.val i : ℕ)
  (2*e 0+e 3+e 4, 2*e 1+e 3+e 5, 2*e 2+e 4+e 5)
noncomputable def restriction (d : ℕ) : (Mon 6 d → ℂ) →ₗ[ℂ] (ℕ × ℕ × ℕ → ℂ) where
  toFun c b := ∑ a : Mon 6 d, if resExp a = b then c a else 0
  map_add' c e := by ext b; simp [← Finset.sum_add_distrib, apply_ite₂ (· + ·)]
  map_smul' r c := by ext b; simp [Finset.mul_sum, mul_ite]
noncomputable abbrev Van (d : ℕ) := (restriction d).ker
/-- Number of distinct monomials surviving substitution, computed by finite enumeration. -/
def imageCount (d : ℕ) := (univ.image (@resExp d)).card
/-- For each ternary quadratic monomial choose the corresponding redundant product: the square of a mixed coordinate or a product of two distinct mixed coordinates. -/
def redundant (a : Mon 3 2) : Mon 6 2 := ⟨![0,0,0,a.val 0,a.val 1,a.val 2], by simpa [Fin.sum_univ_succ] using a.property⟩
theorem main : (∃ E : Van 2 ≃ₗ[ℂ] (Mon 3 2 → ℂ), ∀ c a, E c a = c.val (redundant a)) ∧
  Module.finrank ℂ (Van 3) = 28 ∧ ∀ d, Module.finrank ℂ (Van d) = Fintype.card (Mon 6 d) - imageCount d := by sorry
end OMA.S_mo_220581
