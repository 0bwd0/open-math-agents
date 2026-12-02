import OMAStatements.S_mo_321713
import Mathlib

namespace W254Hopf

abbrev G2 := Multiplicative (ZMod 2)
abbrev HH := MonoidAlgebra ℂ G2

noncomputable def ψ (h : G2) : HH →ₗ[ℂ] ℂ :=
  (Finsupp.lapply h) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

noncomputable def φ (h : G2) : TensorProduct ℂ HH HH →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (ψ h) (ψ h))

lemma ψ_single (h g : G2) (a : ℂ) : ψ h (MonoidAlgebra.single g a) = if g = h then a else 0 := by
  simp [ψ, MonoidAlgebra.coeffLinearEquiv, Finsupp.single_apply]

lemma comul_s (g : G2) : Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g (1:ℂ) : HH) =
    MonoidAlgebra.single g (1:ℂ) ⊗ₜ MonoidAlgebra.single g (1:ℂ) := by
  simp

lemma φ_comul (h : G2) : φ h ∘ₗ Coalgebra.comul = ψ h := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  ext
  simp [MonoidAlgebra.lsingle_apply, φ, ψ_single]

end W254Hopf

theorem OMA.solution : type_of% @OMA.S_mo_321713.main := by
  refine ⟨W254Hopf.HH, inferInstance, inferInstance, ?_, ?_⟩
  · intro hs
    obtain ⟨c, hc⟩ := hs (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1)
    have := congrArg (W254Hopf.ψ (Multiplicative.ofAdd (1 : ZMod 2))) hc
    rw [MonoidAlgebra.coe_algebraMap] at this
    simp [W254Hopf.ψ_single] at this
    rw [if_neg (by decide)] at this
    exact zero_ne_one this
  · intro d hd
    apply MonoidAlgebra.lhom_ext'
    intro g
    ext x
    have key : ∀ h, W254Hopf.ψ h (d (MonoidAlgebra.single g 1)) = 0 := by
      intro h
      have := congrArg (W254Hopf.φ h) (LinearMap.congr_fun hd (MonoidAlgebra.single g 1))
      have e1 := LinearMap.congr_fun (W254Hopf.φ_comul h) (d (MonoidAlgebra.single g 1))
      simp only [LinearMap.comp_apply] at this e1
      rw [e1, W254Hopf.comul_s] at this
      simp [W254Hopf.φ, W254Hopf.ψ_single] at this
      split_ifs at this with hgh
      · linear_combination -this
      · simpa using this
    have := key x
    simp only [W254Hopf.ψ, LinearMap.comp_apply] at this
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, LinearMap.zero_apply]
    exact this
