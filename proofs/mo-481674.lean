import OMAStatements.S_mo_481674
import Mathlib.Tactic.Ring

namespace OMA.S_mo_481674

open PowerSeries

private def row (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun q => (R n q : ℚ))

private noncomputable def G (n : ℕ) : PowerSeries ℚ := (1 + X) * row n

private lemma row0 : (1 - X) * row 0 = 1 := by
  rw [sub_mul, one_mul]
  ext q
  cases q with
  | zero => norm_num [row, R, coeff_zero_X_mul]
  | succ q => simp [row, R, coeff_succ_X_mul, coeff_one]

private lemma rowStep (n : ℕ) :
    (1 - X) * row (n+1) = row n + (1 + X) * derivative (R := ℚ) (row n) := by
  rw [sub_mul, one_mul, add_mul, one_mul]
  ext q
  cases q with
  | zero =>
    simp only [map_sub, map_add, coeff_zero_X_mul, sub_zero, add_zero,
      coeff_derivative, row, coeff_mk]
    rw [R, Nat.cast_add]
    norm_num
  | succ q =>
    simp only [map_sub, map_add, coeff_succ_X_mul, coeff_derivative, row, coeff_mk]
    rw [R]
    push_cast
    ring

private lemma G0 : (1 - X) * G 0 = 1 + X := by
  rw [G, ← mul_left_comm, row0, mul_one]

private lemma Gstep (n : ℕ) :
    (1 - X) * G (n+1) = (1 + X) * derivative (R := ℚ) (G n) := by
  unfold G
  rw [← mul_left_comm, rowStep, Derivation.leibniz, map_add, derivative_one,
    derivative_X, zero_add, smul_eq_mul, smul_eq_mul]
  ring

end OMA.S_mo_481674

open PowerSeries OMA.S_mo_481674 in
theorem OMA.solution : type_of% @OMA.S_mo_481674.main := by
  intro B hB hDiff n
  have hs : PowerSeries.HasSubst B := .of_constantCoeff_zero' hB
  let σ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.substAlgHom hs
  have hminus : σ (1 - X) = 1 - B := by rw [map_sub, map_one, substAlgHom_X]
  have hplus : σ (1 + X) = 1 + B := by rw [map_add, map_one, substAlgHom_X]
  have hnz : 1 - B ≠ 0 := by
    intro hz
    have he := congrArg (PowerSeries.constantCoeff (R := ℚ)) hz
    norm_num [hB] at he
  have hi : ∀ k : ℕ, ((derivative (R := ℚ) : PowerSeries ℚ → PowerSeries ℚ)^[k+1]) B
      = σ (G k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_one]
      apply mul_right_cancel₀ hnz
      rw [hDiff]
      have he := congrArg σ G0
      rw [map_mul, hminus, hplus, mul_comm] at he
      exact he.symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change derivative (R := ℚ) (PowerSeries.substAlgHom hs (G k)) = σ (G (k+1))
      rw [coe_substAlgHom hs, derivative_subst hs, ← coe_substAlgHom hs]
      apply mul_right_cancel₀ hnz
      rw [mul_assoc, hDiff]
      have he := congrArg σ (Gstep k)
      rw [map_mul, map_mul, hminus, hplus] at he
      change σ (derivative (R := ℚ) (G k)) * (1+B) = σ (G (k+1)) * (1-B)
      rw [mul_comm (σ (derivative (R := ℚ) (G k))), mul_comm (σ (G (k+1)))]
      exact he.symm
  rw [← constantCoeff_iterate_derivative, hi]
  change (R n 0 : ℚ) = PowerSeries.constantCoeff (PowerSeries.substAlgHom hs (G n))
  rw [coe_substAlgHom hs]
  change (R n 0 : ℚ) = MvPowerSeries.constantCoeff (PowerSeries.subst B (G n))
  rw [constantCoeff_subst_of_constantCoeff_zero hB]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, G, map_mul]
  simp only [map_add, map_one, constantCoeff_X, add_zero, one_mul]
  rw [← coeff_zero_eq_constantCoeff_apply, row, coeff_mk]
