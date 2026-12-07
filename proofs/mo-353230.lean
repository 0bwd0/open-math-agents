import OMAStatements.S_mo_353230
import Mathlib

/-! Disproof: `A = diag(0,-5,-5)` (top eigenvalue `ν = 0`) and the skew matrix `S` with
entries `2, 2, 1` above the diagonal (operator norm `3`). The characteristic polynomial of
`A + S` is `(x+4)(x^2+6x+10)`, so every eigenvalue has modulus `4` or `√10`, both larger
than `3 ≥ ‖S‖`. -/

namespace OMA.X353230

open Matrix

def A0 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, -5, 0; 0, 0, -5]
def S0 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 2; -2, 0, 1; -2, -1, 0]

theorem symmA : A0.IsSymm := by
  unfold Matrix.IsSymm A0; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem skewS : S0ᵀ = -S0 := by
  unfold S0; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem eigA : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A0 *ᵥ v = (0:ℝ) • v := by
  refine ⟨![1, 0, 0], ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · ext i; fin_cases i <;> simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem maxA (ν' : ℝ) (h : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A0 *ᵥ v = ν' • v) : ν' ≤ 0 := by
  obtain ⟨v, hv0, hv⟩ := h
  by_contra hpos
  push Not at hpos
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  apply hv0
  have e0 : v 0 = 0 := by
    rcases h0 with h0 | h0
    · linarith
    · exact h0
  have e1 : v 1 = 0 := by
    have : (ν' + 5) * v 1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have e2 : v 2 = 0 := by
    have : (ν' + 5) * v 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  ext i; fin_cases i <;> simp [e0, e1, e2]

theorem normS : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  have hx := EuclideanSpace.real_norm_sq_eq x
  have hy := EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x)
  have key : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
    rw [mul_pow, hx, hy]
    have : ∀ i, (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x) i = (S0 *ᵥ x.ofLp) i :=
      fun i => rfl
    simp only [this, Fin.sum_univ_three]
    simp [S0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - 2 * x 1 + 2 * x 2)]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x), norm_nonneg x]

theorem eigM (μ : ℂ) (h : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (A0 + S0).map Complex.ofReal *ᵥ v = μ • v) :
    (μ + 4) * (μ ^ 2 + 6 * μ + 10) = 0 := by
  obtain ⟨v, hv0, hv⟩ := h
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [A0, S0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  let N : Matrix (Fin 3) (Fin 3) ℂ := !![-μ, 2, 2; -2, -5 - μ, 1; -2, -1, -5 - μ]
  have hN : N *ᵥ v = 0 := by
    ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
  have hdet : N.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hN⟩
  rw [Matrix.det_fin_three] at hdet
  simp [N] at hdet
  linear_combination -hdet

theorem normμ (μ : ℂ) (h : (μ + 4) * (μ ^ 2 + 6 * μ + 10) = 0) : 9 < ‖μ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases mul_eq_zero.mp h with h | h
  · have : μ = -4 := by linear_combination h
    subst this; norm_num
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [pow_two] at hre him
    have : μ.im * (μ.re + 3) = 0 := by linarith
    rcases mul_eq_zero.mp this with hb | ha
    · rw [hb] at hre; nlinarith [sq_nonneg (μ.re + 3)]
    · have : μ.re = -3 := by linarith
      rw [this] at hre; nlinarith

end OMA.X353230

open OMA.X353230 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353230.main) := by
  intro h
  obtain ⟨μ, hμ, -, hle⟩ := h 3 A0 S0 0 symmA skewS eigA maxA
  have h1 := normμ μ (eigM μ hμ)
  have h2 : ‖((0:ℝ):ℂ) - μ‖ ≤ 3 := hle.trans normS
  simp at h2
  nlinarith [norm_nonneg μ]
