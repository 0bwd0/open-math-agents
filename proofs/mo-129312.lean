import OMAStatements.S_mo_129312
import Mathlib

namespace W232C
open Matrix

noncomputable def toC {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

theorem toC_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    toC A v = A *ᵥ v := by
  simp [toC]

theorem toC_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : toC (A * B) = toC A * toC B := by
  ext1 v
  simp [toC_apply, mulVec_mulVec]

theorem toC_one {N : ℕ} : toC (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext1 v
  simp [toC_apply]

theorem toC_zero {N : ℕ} : toC (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext1 v
  simp [toC_apply]

noncomputable def unitC {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (h : IsUnit A.det) :
    ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ))ˣ :=
  ⟨toC A, toC A⁻¹, by rw [← toC_mul, mul_nonsing_inv _ h, toC_one],
    by rw [← toC_mul, nonsing_inv_mul _ h, toC_one]⟩

theorem inv_toC {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Ring.inverse (toC A) = toC A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Ring.inverse_unit (unitC A h)
  · rw [nonsing_inv_apply_not_isUnit _ h, toC_zero]
    apply Ring.inverse_non_unit
    rintro ⟨v, hv⟩
    apply h
    rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
    intro y
    refine ⟨(↑v⁻¹ : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) y, ?_⟩
    rw [← toC_apply, ← hv, ← ContinuousLinearMap.mul_apply, Units.mul_inv]
    rfl

noncomputable def Lmap (N : ℕ) :
    (Fin N → Fin N → ℝ) →ₗ[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) where
  toFun Ω := toC (Matrix.of Ω)
  map_add' a b := by
    ext1 v
    show toC (of a + of b) v = toC (of a) v + toC (of b) v
    rw [toC_apply, toC_apply, toC_apply, add_mulVec]
  map_smul' c a := by
    ext1 v
    show toC (c • of a) v = c • toC (of a) v
    rw [toC_apply, toC_apply, smul_mulVec]

end W232C

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_129312.main := by
  intro N lam w Ω hdet
  have hu : IsUnit (OMA.S_mo_129312.sysMat lam Ω).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨?_, ?_⟩
  · simp [OMA.S_mo_129312.flow, OMA.S_mo_129312.fixedPt, mulVec_mulVec, mul_nonsing_inv _ hu]
  let Lc := LinearMap.toContinuousLinearMap (W232C.Lmap N)
  have hT : (fun Ω' => W232C.toC (OMA.S_mo_129312.sysMat lam Ω')) =
      fun Ω' => Lc Ω' + W232C.toC (lam • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    funext Ω'
    ext1 v
    simp [OMA.S_mo_129312.sysMat, W232C.toC_apply, add_mulVec, Lc, W232C.Lmap]
  have hTd : HasFDerivAt (fun Ω' => W232C.toC (OMA.S_mo_129312.sysMat lam Ω')) Lc Ω := by
    rw [hT]
    exact Lc.hasFDerivAt.add_const _
  have hI := (hasFDerivAt_ringInverse (W232C.unitC _ hu)).comp Ω hTd
  have hR := hI.clm_apply (hasFDerivAt_const w Ω)
  have hRe : (fun Ω' => ((Ring.inverse ∘ fun Ω' => W232C.toC (OMA.S_mo_129312.sysMat lam Ω')) Ω') w)
      = OMA.S_mo_129312.fixedPt lam w := by
    funext Ω'
    simp only [Function.comp_apply, W232C.inv_toC, W232C.toC_apply]
    rfl
  rw [hRe] at hR
  obtain ⟨DR, hR', hDR⟩ : ∃ DR : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      HasFDerivAt (OMA.S_mo_129312.fixedPt lam w) DR Ω ∧ ∀ H, DR H =
        -((OMA.S_mo_129312.sysMat lam Ω)⁻¹ *ᵥ (of H *ᵥ OMA.S_mo_129312.fixedPt lam w Ω)) := by
    refine ⟨_, hR, fun H => ?_⟩
    simp [ContinuousLinearMap.mulLeftRight_apply, W232C.unitC, W232C.toC_apply, Lc, W232C.Lmap,
      OMA.S_mo_129312.fixedPt]
  set r := OMA.S_mo_129312.fixedPt lam w with hr
  set Mi := (OMA.S_mo_129312.sysMat lam Ω)⁻¹ with hMi
  have hRi : ∀ i, HasFDerivAt (fun Ω' => r Ω' i)
      ((ContinuousLinearMap.proj i).comp DR) Ω := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.comp Ω hR'
  have hq : OMA.S_mo_129312.q lam w =
      fun Ω' => ∑ i ∈ Finset.univ, (r Ω' i * r Ω' i - w i * r Ω' i) := by
    funext Ω'
    simp [OMA.S_mo_129312.q, dotProduct, Finset.sum_sub_distrib, hr]
  have hD := HasFDerivAt.sum (u := Finset.univ)
    (fun i _ => ((hRi i).mul (hRi i)).sub ((hRi i).const_mul (w i)))
  replace hD := hD.congr_of_eventuallyEq (f₁ := OMA.S_mo_129312.q lam w)
    (Filter.Eventually.of_forall fun Ω' => by rw [hq]; simp)
  refine ⟨hD.differentiableAt, fun H => ?_⟩
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hDR]
  have key : ∀ z : Fin N → ℝ, (∑ i, (2 * r Ω i - w i) * z i) =
      ((2 : ℝ) • r Ω - w) ⬝ᵥ z := by
    intro z
    simp [dotProduct, sub_mul]
  have e1 : ∀ i, r Ω i * (-(Mi *ᵥ (of H *ᵥ r Ω))) i + r Ω i * (-(Mi *ᵥ (of H *ᵥ r Ω))) i
      - w i * (-(Mi *ᵥ (of H *ᵥ r Ω))) i
      = (2 * r Ω i - w i) * (-(Mi *ᵥ (of H *ᵥ r Ω))) i := by
    intro i; ring
  simp only [e1]
  rw [key, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose]
  simp only [OMA.S_mo_129312.gradQ, ← hr, ← hMi]
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Finset.sum_neg_distrib]
  ring
