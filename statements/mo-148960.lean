import Mathlib

/-!
# CM Hodge structures
[Source](https://mathoverflow.net/questions/148960)
-/

namespace OMA.S_mo_148960

open scoped TensorProduct

/-- Complex conjugation on `ℂ ⊗[ℚ] V` fixing `V`. -/
noncomputable def conjV (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ).toLinearMap.restrictScalars ℚ).rTensor V

/-- A pure rational Hodge structure on a `ℚ`-vector space `V`. -/
structure PureHodgeStructure (V : Type*) [AddCommGroup V] [Module ℚ V] where
  weight : ℤ
  piece : ℤ → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  zero_of_ne : ∀ p q, p + q ≠ weight → piece p q = ⊥
  iSup_eq_top : (⨆ p : ℤ, piece p (weight - p)) = ⊤
  indep : iSupIndep (fun p : ℤ => piece p (weight - p))
  conj_mem : ∀ p q x, x ∈ piece p q → conjV V x ∈ piece q p

/-- A polarization on a pure rational Hodge structure `H`. -/
structure Polarization (V : Type*) [AddCommGroup V] [Module ℚ V]
    (H : PureHodgeStructure V) where
  form : LinearMap.BilinForm ℚ V
  symm_or_alt : ∀ x y, form x y = (-1 : ℚ) ^ H.weight * form y x
  orth : ∀ p q p' q' x y, x ∈ H.piece p q → y ∈ H.piece p' q' →
    (p' ≠ q ∨ q' ≠ p) → form.baseChange ℂ x y = 0
  pos_def : ∀ p q (x : ℂ ⊗[ℚ] V), x ∈ H.piece p q → x ≠ 0 →
    0 < (Complex.I ^ (p - q) * form.baseChange ℂ x (conjV V x)).re ∧
    (Complex.I ^ (p - q) * form.baseChange ℂ x (conjV V x)).im = 0

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (H : PureHodgeStructure V) (_ : Polarization V H)
      (F : Type) [Field F] [NumberField F]
      (ι : F →ₐ[ℚ] (V →ₗ[ℚ] V)),
      (∀ a p q x, x ∈ H.piece p q → (ι a).baseChange ℂ x ∈ H.piece p q) →
      Module.finrank ℚ F = Module.finrank ℚ V →
      NumberField.IsCMField F := by
  sorry

end OMA.S_mo_148960
