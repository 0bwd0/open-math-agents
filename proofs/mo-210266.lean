import OMAStatements.S_mo_210266
import Mathlib

open PowerSeries OMA.S_mo_210266
private theorem iterCoeff (p : PowerSeries ℚ) (j m : ℕ) :
    coeff m (((derivative ℚ)^[j]) p) = coeff (m+j) p * ((m+j).descFactorial j : ℕ) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, coeff_derivative]
    rw [← Nat.add_assoc, Nat.succ_descFactorial_succ]
    push_cast
    ring

private theorem term_eq (f g : ℕ → ℕ) (n j : ℕ) (h : j < n) :
    ((f (j+1) : ℚ) * n.choose j / (j+1)) *
      ∑ l ∈ (Finset.range (j+1)).finsuppAntidiag n, ∏ i ∈ Finset.range (j+1), (g (l i) : ℚ) =
    (coeff n) (C ((f (j+1) : ℚ) / (j+1).factorial) *
        (X ^ j * ((derivative ℚ)^[j]) ((ogf g) ^ (j+1)))) := by
  rw [coeff_C_mul]
  have hn := Nat.sub_add_cancel h.le
  conv_rhs => enter [2]; rw [← hn, coeff_X_pow_mul, iterCoeff, hn]
  rw [coeff_pow, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
  simp only [ogf, coeff_mk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (j.factorial : ℚ) ≠ 0 := by positivity
  have hj' : (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg n
  rw [ncOGF, coeff_mk, map_add, map_sum, coeff_C]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact term_eq f g n j (Finset.mem_range.mp hj)
