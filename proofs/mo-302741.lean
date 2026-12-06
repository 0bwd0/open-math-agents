import OMAStatements.S_mo_302741
import Mathlib

open Matrix Complex

theorem OMA.starMulSelf (c : ℂ) (h : ‖c‖ = 1) : star c * c = 1 := by
  rw [Complex.star_def, Complex.conj_mul', h]; simp

theorem OMA.normOfStar (c : ℂ) (h : star c * c = 1) : ‖c‖ = 1 := by
  rw [Complex.star_def, Complex.conj_mul'] at h
  have h2 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2

theorem OMA.unitSmul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hU : Uᴴ * U = 1)
    (hc : ‖c‖ = 1) : (c • U)ᴴ * (c • U) = 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU,
    OMA.starMulSelf c hc, one_smul]

theorem OMA.detNorm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    ‖U.det‖ = 1 := by
  apply OMA.normOfStar
  have := congrArg Matrix.det hU
  rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this

theorem OMA.sandwich {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (c • U) * A * (c • U)ᵀ = (c ^ 2) • (U * A * Uᵀ) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]

theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hU, hd, hD⟩ ζ hζ
    have hζn : ‖ζ‖ = 1 := by
      have : ‖ζ‖ ^ k = 1 := by rw [← norm_pow, hζ, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 this
    have hδ := OMA.detNorm U hU
    have hδ0 : U.det ≠ 0 := by intro h; rw [h, norm_zero] at hδ; exact zero_ne_one hδ
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / U.det) hn
    have hμn : ‖μ‖ = 1 := by
      have : ‖μ‖ ^ n = 1 := by rw [← norm_pow, hμ, norm_div, hζn, hδ]; norm_num
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
    have hW : (μ • U)ᴴ * (μ • U) = 1 := OMA.unitSmul U μ hU hμn
    have hdet : (μ • U).det = ζ := by
      rw [Matrix.det_smul, Fintype.card_fin, hμ, div_mul_cancel₀ _ hδ0]
    have hS : (μ • U) * A * (μ • U)ᵀ = (μ ^ 2) • diagonal (fun i => (d i : ℂ)) := by
      rw [OMA.sandwich, hD]
    refine ⟨μ • U, d, μ ^ 2, hW, hdet, hd, by rw [norm_pow, hμn, one_pow], hS, ?_⟩
    have := congrArg Matrix.det hS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, Matrix.det_smul,
      Fintype.card_fin] at this
    rw [← this]; ring
  · intro h
    obtain ⟨W, d, phase, hW, -, hd, hp, hS, -⟩ := h 1 (one_pow k)
    obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq phase⁻¹ (by norm_num : 0 < 2)
    have hνn : ‖ν‖ = 1 := by
      have : ‖ν‖ ^ 2 = 1 := by rw [← norm_pow, hν, norm_inv, hp, inv_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    have hp0 : phase ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp
    refine ⟨ν • W, d, OMA.unitSmul W ν hW hνn, hd, ?_⟩
    rw [OMA.sandwich, hS, smul_smul, hν, inv_mul_cancel₀ hp0, one_smul]
