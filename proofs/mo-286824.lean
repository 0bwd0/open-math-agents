import OMAStatements.S_mo_286824
import Mathlib
open OMA.S_mo_286824 Set MeasureTheory MvPolynomial
private noncomputable abbrev P : Form 1 := X 0 + X 1
private lemma jac (x : Fin 2 → ℝ) : valF (pderiv 0 P) x = 1 := by
  simp [P, valF, pderiv_X]
private lemma ev (t : ℝ) (u : Fin 1 → ℝ) : valF P (Fin.cons t u) = t + u 0 := by
  simp only [valF, P, map_add, eval₂Hom_X']
  rfl
private lemma area (m A B : ℝ) (hAB : A ≤ B)
    (hs : slice P 0 1 0 1 m = Icc (fun _ : Fin 1 => A) (fun _ => B)) :
    G P 0 1 0 1 m = B - A := by
  simp only [G, jac, hs]
  simp [Measure.real, Real.volume_Icc_pi, ENNReal.toReal_ofReal (sub_nonneg.mpr hAB)]
private lemma leftPiece (m : ℝ) (hm : m ∈ Icc (0:ℝ) 1) : G P 0 1 0 1 m = m := by
  rw [area m 0 m hm.1, sub_zero]
  ext u
  simp only [slice, mem_setOf_eq, mem_Icc, ev, Pi.le_def, Fin.forall_fin_one, Pi.zero_apply, Pi.one_apply]
  obtain ⟨h0,h1⟩ := hm
  constructor
  · rintro ⟨⟨hu,hv⟩,t,⟨ht,ht'⟩,he⟩
    exact ⟨hu, by linarith⟩
  · rintro ⟨hu,hv⟩
    exact ⟨⟨hu, by linarith⟩,m-u 0,⟨by linarith,by linarith⟩,by ring⟩
private lemma rightPiece (m : ℝ) (hm : m ∈ Icc (1:ℝ) 2) : G P 0 1 0 1 m = 2-m := by
  obtain ⟨h1,h2⟩ := hm
  rw [area m (m-1) 1 (by linarith)]
  · ring
  ext u
  simp only [slice, mem_setOf_eq, mem_Icc, ev, Pi.le_def, Fin.forall_fin_one, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨⟨hu,hv⟩,t,⟨ht,ht'⟩,he⟩
    exact ⟨by linarith,hv⟩
  · rintro ⟨hu,hv⟩
    exact ⟨⟨by linarith,hv⟩,m-u 0,⟨by linarith,by linarith⟩,by ring⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286824.main) := by
  intro h
  obtain ⟨C,hC⟩ := h 1 1 P (by decide) ((isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)) 0 1 0 1 (by norm_num) (by intro i; norm_num) (by intros; rw [jac]; norm_num)
  obtain ⟨v,hv,-⟩ := hC 1
  have hl : (1:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hr : (1:ℝ) ∈ Icc (1:ℝ) 2 := by constructor <;> norm_num
  have L := (hasDerivAt_id (1:ℝ)).hasDerivWithinAt.congr leftPiece (leftPiece 1 hl)
  have R := ((hasDerivAt_const (1:ℝ) (2:ℝ)).sub (hasDerivAt_id (1:ℝ))).hasDerivWithinAt.congr rightPiece (rightPiece 1 hr)
  have uL := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) 1 hl
  have uR := uniqueDiffOn_Icc (by norm_num : (1:ℝ)<2) 1 hr
  have eL := (hv.hasDerivWithinAt.derivWithin uL).symm.trans (L.derivWithin uL)
  have eR := (hv.hasDerivWithinAt.derivWithin uR).symm.trans (R.derivWithin uR)
  linarith
