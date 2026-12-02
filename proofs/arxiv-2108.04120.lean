import OMAStatements.S_arxiv_2108_04120
import Mathlib

open scoped ComplexOrder

namespace OMA.S_arxiv_2108_04120

private noncomputable def L_ce : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

private noncomputable def h_ce : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]

private lemma exp_diag_ce (z : ℂ) :
    e (z • L_ce) = Matrix.diagonal ![1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)] := by
  unfold e L_ce
  have hsmul : (2 * (Real.pi : ℂ) * Complex.I) • (z • Matrix.diagonal ![(0 : ℂ), 1]) =
      Matrix.diagonal ![0, 2 * (Real.pi : ℂ) * Complex.I * z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, smul_eq_mul]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.exp_def]
  fin_cases i
  · simp
  · simp [← Complex.exp_eq_exp_ℂ]

private lemma h_ce_posDef : h_ce.PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h_ce, Matrix.conjTranspose, map_ofNat]
  · intro x hx
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * h_ce i j * xj) =
        ((star (x 0) * x 0 + star (x 1) * x 1) + star (x 0 + x 1) * (x 0 + x 1)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have hinner : ∀ i : Fin 2, (x.sum fun j xj => star (x i) * h_ce i j * xj) =
          ∑ j : Fin 2, star (x i) * h_ce i j * x j := fun i =>
        Finsupp.sum_fintype _ _ (fun _ => by simp)
      simp_rw [hinner]
      simp [h_ce, Fin.sum_univ_two]
      ring
    rw [hsum]
    have h0 : 0 ≤ star (x 0) * x 0 := by
      change 0 ≤ (starRingEnd ℂ) (x 0) * x 0
      rw [Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖x 0‖
    have h1 : 0 ≤ star (x 1) * x 1 := by
      change 0 ≤ (starRingEnd ℂ) (x 1) * x 1
      rw [Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖x 1‖
    have h01 : 0 ≤ star (x 0 + x 1) * (x 0 + x 1) := by
      change 0 ≤ (starRingEnd ℂ) (x 0 + x 1) * (x 0 + x 1)
      rw [Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖x 0 + x 1‖
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hpos : 0 < star (x 0) * x 0 + star (x 1) * x 1 := by
      rcases hne with hne0 | hne1
      · have hp : 0 < star (x 0) * x 0 := by
          change 0 < (starRingEnd ℂ) (x 0) * x 0
          rw [Complex.conj_mul']
          exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hne0)
        exact add_pos_of_pos_of_nonneg hp h1
      · have hp : 0 < star (x 1) * x 1 := by
          change 0 < (starRingEnd ℂ) (x 1) * x 1
          rw [Complex.conj_mul']
          exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hne1)
        exact add_pos_of_nonneg_of_pos h0 hp
    exact add_pos_of_pos_of_nonneg hpos h01

end OMA.S_arxiv_2108_04120

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  open OMA.S_arxiv_2108_04120 in
  intro H
  have h1 := H 2 1 L_ce
  have hL_herm : L_ce.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L_ce, Matrix.conjTranspose]
  have hL_im : ∀ i j, (L_ce i j).im = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [L_ce]
  have hL_diag : L_ce.IsDiag := Matrix.isDiag_diagonal _
  have hT_diag : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) T :
      Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
    simp [Matrix.isDiag_one]
  have hTe : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) T :
      Matrix (Fin 2) (Fin 2) ℂ) = e L_ce := by
    have he1 := exp_diag_ce 1
    rw [one_smul, mul_one, Complex.exp_two_pi_mul_I] at he1
    rw [he1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hh : h_ce ∈ Pos (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    refine ⟨h_ce_posDef, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_ce, Matrix.mul_apply, Fin.sum_univ_two]
  have hres := h1 hL_herm hL_im hL_diag hT_diag hTe h_ce hh (1 / 2 : ℂ)
  have he_pos := exp_diag_ce (1 / 2 : ℂ)
  have he_neg : e (-((1 / 2 : ℂ) • L_ce)) = Matrix.diagonal ![1, -1] := by
    have := exp_diag_ce (-(1 / 2 : ℂ))
    rw [neg_smul] at this
    rw [this]
    have hval : 2 * (Real.pi : ℂ) * Complex.I * -(1 / 2 : ℂ) = -(Real.pi * Complex.I) := by ring
    rw [hval, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have he_pos' : e ((1 / 2 : ℂ) • L_ce) = Matrix.diagonal ![1, -1] := by
    rw [he_pos]
    have hval : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I := by ring
    rw [hval, Complex.exp_pi_mul_I]
  rw [he_neg, he_pos'] at hres
  have hentry := congr_fun (congr_fun hres 0) 1
  simp [h_ce, Matrix.mul_apply, Matrix.diagonal] at hentry
  norm_num at hentry
