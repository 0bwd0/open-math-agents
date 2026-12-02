import OMAStatements.S_mo_472231
import Mathlib

namespace OMA.S_mo_472231

private def wEx : Fin 2 → Fin (2 ^ (2 * 1)) → ℝ
  | 0 => ![1, 1, 0, 0]
  | 1 => ![0, 0, 1, -1]

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma hpow2_eq (s t : ℕ) :
    hpow 2 s t = (2 : ℝ)⁻¹ * ((if s / 2 = 1 ∧ t / 2 = 1 then (-1 : ℝ) else 1) *
      (if s % 2 = 1 ∧ t % 2 = 1 then (-1 : ℝ) else 1)) := by
  simp only [hpow, h, pow_one, pow_zero, Nat.div_one, mul_one]
  ring_nf
  rw [show (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ by rw [sq]; exact inv_sqrt_two_mul_self]
  ring

private lemma proof_main :
    ∃ (n p : ℕ) (w : Fin p → Fin (2 ^ (2 * n)) → ℝ), 1 < p ∧ IsPartition n p w := by
  refine ⟨1, 2, wEx, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h0
    fin_cases j
    · have := congr_fun h0 0; simp [wEx] at this
    · have := congr_fun h0 2; simp [wEx] at this
  · intro j s
    fin_cases j <;> fin_cases s <;> simp [wEx]
  · intro j s
    fin_cases j <;> fin_cases s <;>
      simp [hmul, Fin.sum_univ_four, hpow2_eq, wEx] <;> norm_num
  · simp [Fin.sum_univ_two, Fin.sum_univ_four, wEx]
    norm_num
  · constructor
    · intro s
      fin_cases s <;> simp [Fin.sum_univ_two, wEx]
    · intro s
      fin_cases s <;>
        simp [hmul, Fin.sum_univ_two, Fin.sum_univ_four, hpow2_eq, wEx] <;> norm_num

end OMA.S_mo_472231

theorem OMA.solution : type_of% @OMA.S_mo_472231.main := OMA.S_mo_472231.proof_main
