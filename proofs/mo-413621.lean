import OMAStatements.S_mo_413621
import Mathlib

/-!
# MathOverflow 413621: conjugation calculus is discontinuous at `0` on diagonalizable matrices

Let `ω = e^{2πi/3}` and `t = 1/(n+1)`. The matrix
`A = [[0,0,t⁴],[t,0,0],[0,t,0]]` has the distinct eigenvalues `t² ωʲ` (`j = 0, 1, 2`) with
eigenvectors `(t² ω²ʲ, t ωʲ, 1)`. Since `conj (t² ωʲ) = (t² ωʲ)² / t²`, the prescribed image is
`B = A² / t² = [[0,t³,0],[0,0,t³],[1,0,0]]`, which tends to `E₃₁ ≠ 0` while `A → 0`.
The constant zero sequence (image `0`) gives the other limit.
-/

namespace OMA.MO413621

open Filter Matrix
open scoped Topology

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma hω : ω ^ 2 + ω + 1 = 0 := by
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith [hs]

lemma hstar : (starRingEnd ℂ) ω = ω ^ 2 := by
  rw [show ω ^ 2 = -ω - 1 by linear_combination hω]
  apply Complex.ext <;> simp [ω] <;> ring

lemma one_two_ω_ne : (1 + 2 * ω) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [ω] at this

noncomputable def tt (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

lemma tt_ne (n : ℕ) : tt n ≠ 0 := by
  unfold tt
  rw [Complex.ofReal_ne_zero]
  positivity

lemma star_tt (n : ℕ) : (starRingEnd ℂ) (tt n) = tt n := by
  unfold tt; exact Complex.conj_ofReal _

lemma tt_tendsto : Tendsto tt atTop (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at this
  exact this

noncomputable def Atrue (n : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, tt n ^ 4; tt n, 0, 0; 0, tt n, 0]

noncomputable def Btrue (n : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, tt n ^ 3, 0; 0, 0, tt n ^ 3; 1, 0, 0]

noncomputable def Ptrue (n : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![tt n ^ 2, tt n ^ 2 * ω ^ 2, tt n ^ 2 * ω ^ 4; tt n, tt n * ω, tt n * ω ^ 2; 1, 1, 1]

noncomputable def dtrue (n : ℕ) : Fin 3 → ℂ := ![tt n ^ 2, tt n ^ 2 * ω, tt n ^ 2 * ω ^ 2]

def Elim : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 1, 0, 0]

lemma conjImage_true (n : ℕ) : OMA.S_mo_413621.ConjImage (Atrue n) (Btrue n) := by
  have h := hω
  refine ⟨Ptrue n, dtrue n, ?_, ?_, ?_⟩
  · have hdet : (Ptrue n).det = 3 * tt n ^ 3 * (1 + 2 * ω) := by
      rw [Matrix.det_fin_three]
      simp [Ptrue]
      grind
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (tt_ne n))) one_two_ω_ne
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Atrue, Ptrue, dtrue, Matrix.mul_apply, Fin.sum_univ_three] <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Btrue, Ptrue, dtrue, Matrix.mul_apply, Fin.sum_univ_three, Complex.star_def,
        hstar, star_tt] <;> grind

lemma tendsto_matrix {f : ℕ → Matrix (Fin 3) (Fin 3) ℂ} {L : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (L i j))) : Tendsto f atTop (𝓝 L) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j

lemma Atrue_tendsto : Tendsto Atrue atTop (𝓝 0) := by
  apply tendsto_matrix
  have h1 := tt_tendsto
  have h4 : Tendsto (fun n => tt n ^ 4) atTop (𝓝 0) := by simpa using h1.pow 4
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Atrue, h1, h4, tendsto_const_nhds]

lemma Btrue_tendsto : Tendsto Btrue atTop (𝓝 Elim) := by
  apply tendsto_matrix
  have h3 : Tendsto (fun n => tt n ^ 3) atTop (𝓝 0) := by simpa using tt_tendsto.pow 3
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Btrue, Elim, h3, tendsto_const_nhds]

end OMA.MO413621

open OMA.MO413621 Filter Matrix
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  refine ⟨fun b n => if b then Atrue n else 0, fun b n => if b then Btrue n else 0,
    fun b => if b then Elim else 0, ?_, ?_⟩
  · simp only [Bool.false_eq_true, if_false, if_true]
    intro h
    have := congrFun (congrFun h 2) 0
    simp [Elim] at this
  · intro b
    cases b
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨fun n => ⟨1, 0, by simp, by simp, by simp⟩, tendsto_const_nhds,
        tendsto_const_nhds⟩
    · simp only [if_true]
      exact ⟨conjImage_true, Atrue_tendsto, Btrue_tendsto⟩
