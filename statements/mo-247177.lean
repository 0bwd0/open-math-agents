import Mathlib
/-! # The zeta function of a finite category determines the finite category?
https://mathoverflow.net/questions/247177

A positive family: every finite discrete category is determined, even among arbitrary finite categories. We count chains ending at each object by extending them one arrow at a time. The zeta coefficients expand exp(sum_{n≥1} #N_n t^n/n) by its exponential series (only powers up to the coefficient index contribute).
-/
namespace OMA.S_mo_247177
open CategoryTheory
noncomputable section
variable (C : Type) [SmallCategory C] [Fintype C] [∀ x y : C, Fintype (x ⟶ y)]
def paths : ℕ → C → ℕ
| 0, _ => 1
| n+1, y => ∑ x, paths n x * Fintype.card (x ⟶ y)
def chainLog : PowerSeries ℚ := PowerSeries.mk fun n => (∑ y, paths C n y : ℕ) / (n : ℚ)
def zeta (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n+1), PowerSeries.coeff n (chainLog C ^ k) / (k.factorial : ℚ)
/-- If the zeta function agrees with that of a discrete category, the object sets are in bijection and every arrow is an identity (the source has only identity endomorphisms and no arrows between different objects). -/
theorem main : ∀ (C : Type) [SmallCategory C] [Fintype C] [Nonempty C] [∀ x y : C, Fintype (x ⟶ y)] (I : Type) [Fintype I] [Nonempty I], zeta C = zeta (Discrete I) → Nonempty (C ≃ I) ∧ (∀ x : C, Subsingleton (x ⟶ x)) ∧ (∀ x y : C, x ≠ y → IsEmpty (x ⟶ y)) := by sorry
end
end OMA.S_mo_247177
