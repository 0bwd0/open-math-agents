import OMAStatements.S_mo_231678
import Mathlib
open OMA.S_mo_231678 Matrix
private lemma aid : structuredA (m := 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  unfold structuredA
  have hm : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by ext i j; by_cases h : i=j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  rw [hm]
  simp
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231678.main) := by
  intro H
  obtain ⟨μ,hμ,h⟩ := H 2 1 (by decide) 1 (by intro i j; simp [Matrix.one_apply]; split <;> norm_num) (by intro i; simp [Matrix.one_apply]) (fun _ => -1) (by intro i; exact Matrix.isHermitian_one.neg)
  rw [aid, one_mul] at h
  let z : ℂ := 1 + (μ : ℂ)
  have hb : structuredB (n := 2) (m := 1) (fun _ => -1) μ = algebraMap ℂ _ z := by
    unfold structuredB
    have he : (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) - (μ : ℂ) • (-1)) = z • (1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := by ext1 k; change _ = z • (1 : Matrix _ _ ℂ); simp [z, add_smul]
    rw [he, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one, Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [hb] at h
  have hz : z ∈ spectrum ℂ (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) z) := by simp
  have hl : ‖z‖ₑ ≤ spectralRadius ℂ (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) z) := le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  have ht : ‖z‖ₑ < 1 := hl.trans_lt h
  have hnorm : ‖z‖ < 1 := ENNReal.coe_lt_coe.mp (show (‖z‖₊ : ENNReal) < (↑(1 : NNReal) : ENNReal) from ht)
  have heq : z = ((1 + μ : ℝ) : ℂ) := by simp [z]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hnorm
  linarith
