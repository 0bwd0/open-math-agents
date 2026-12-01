import OMAStatements.S_mo_480436
import Mathlib

open OMA.S_mo_480436

private noncomputable def J0 : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![-v 1, v 0, -v 3, v 2, -v 5, v 4]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

private noncomputable def A1 : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![0, 0, 0, 0, v 4, -v 5]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

private noncomputable def A2 : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![0, 0, 0, 0, -v 5, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

private noncomputable def Jex (x : M) : M →L[ℝ] M :=
  J0 + (x 0) • A1 + ((x 0) ^ 2) • A2

private noncomputable def JN0 : N →L[ℝ] N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![-v 1, v 0, -v 3, v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

private noncomputable def phi : N ≃L[ℝ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![⟨v 0, v 1⟩, ⟨v 2, v 3⟩]
      invFun := fun z => ![(z 0).re, (z 0).im, (z 1).re, (z 1).im]
      map_add' := fun u v => by ext i; fin_cases i <;> apply Complex.ext <;> simp
      map_smul' := fun r v => by ext i; fin_cases i <;> apply Complex.ext <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext i; fin_cases i <;> apply Complex.ext <;> simp }

private def e0 : M := ![1, 0, 0, 0, 0, 0]
private def e4 : M := ![0, 0, 0, 0, 1, 0]

private lemma fderiv_Jex_apply_zero (u : M) :
    fderiv ℝ (fun y : M => Jex y u) 0 =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0).smulRight (A1 u) := by
  let p0 : M →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0
  have h1 : HasFDerivAt (fun _ : M => J0 u) (0 : M →L[ℝ] M) 0 := hasFDerivAt_const (J0 u) 0
  have h2 : HasFDerivAt (fun y : M => y 0 • A1 u) (p0.smulRight (A1 u)) 0 :=
    (p0.hasFDerivAt (x := 0)).smul_const (A1 u)
  have h3 : HasFDerivAt (fun y : M => (y 0 ^ 2) • A2 u) (0 : M →L[ℝ] M) 0 := by
    have hpow := ((p0.hasFDerivAt (x := 0)).pow 2).smul_const (A2 u)
    simpa [p0] using hpow
  have hsum : HasFDerivAt (fun y : M => Jex y u) (p0.smulRight (A1 u)) 0 := by
    have h := (h1.add h2).add h3
    simpa [Jex] using h
  exact hsum.fderiv

theorem OMA.solution : type_of% @OMA.S_mo_480436.main := by
  refine ⟨Jex, fun _ => JN0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : ContDiff ℝ ⊤ (fun x : M => x 0) := contDiff_apply ℝ ℝ 0
    exact (contDiff_const.add (h0.smul contDiff_const)).add ((h0.pow 2).smul contDiff_const)
  · intro x v
    ext i
    fin_cases i <;> simp [Jex, J0, A1, A2] <;> ring
  · refine ⟨fun _ => e0, fun _ => e4, contDiff_const, contDiff_const, 0, ?_⟩
    intro h
    have h5 := congrFun h 5
    simp only [nijenhuis, VectorField.lieBracket, fderiv_Jex_apply_zero] at h5
    simp [Jex, J0, A1, A2, e0, e4] at h5
  · exact contDiff_const
  · intro p v
    ext i
    fin_cases i <;> simp [JN0]
  · intro p v
    ext i
    fin_cases i <;> simp [Jex, J0, A1, A2, JN0, inc]
  · intro X Y hX hY p
    have hdX : DifferentiableAt ℝ X p := hX.differentiable (by simp) p
    have hdY : DifferentiableAt ℝ Y p := hY.differentiable (by simp) p
    have hfX : fderiv ℝ (fun y => JN0 (X y)) p = JN0.comp (fderiv ℝ X p) :=
      (JN0.hasFDerivAt.comp p hdX.hasFDerivAt).fderiv
    have hfY : fderiv ℝ (fun y => JN0 (Y y)) p = JN0.comp (fderiv ℝ Y p) :=
      (JN0.hasFDerivAt.comp p hdY.hasFDerivAt).fderiv
    have hsq : ∀ v : N, JN0 (JN0 v) = -v := by
      intro v; ext i; fin_cases i <;> simp [JN0]
    simp only [nijenhuis, VectorField.lieBracket, hfX, hfY, ContinuousLinearMap.comp_apply,
      map_add, map_sub, hsq]
    abel
  · refine ⟨phi, fun p v => ?_⟩
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [phi, JN0]
