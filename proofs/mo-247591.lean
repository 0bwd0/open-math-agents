import OMAStatements.S_mo_247591
import Mathlib

open PowerSeries

private theorem geom_inv (d : ℤ) : (1 + C d * X) * mk (fun k => (-d)^k) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_mk, coeff_one]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mk, pow_succ]
    simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_247591.main := by
  intro n d S h i hi hin
  let G : PowerSeries ℤ := mk (fun k => (-(d : ℤ))^k)
  have hg : (1 + C (d : ℤ) * X) * G = 1 := geom_inv _
  have hg2 : (1 + C (d : ℤ) * X)^2 * G^2 = 1 := by rw [← mul_pow, hg, one_pow]
  have hs : S = G^2 := by
    linear_combination G^2 * h - S * hg2
  have hc (k : ℕ) : coeff k S = ((k : ℤ)+1) * (-(d : ℤ))^k := by
    rw [hs, pow_two, coeff_mul]
    simp only [G, coeff_mk, ← pow_add]
    trans ∑ _x ∈ Finset.antidiagonal k, (-(d : ℤ))^k
    · exact Finset.sum_congr rfl fun x hx => by rw [Finset.mem_antidiagonal.1 hx]
    · simp [nsmul_eq_mul]
  have rearrange (a b x y z : PowerSeries ℤ) : a*x*y*(b*z) = (a*b)*(x*y*z) := by ac_rfl
  rw [hc, mul_pow, ← map_pow, rearrange]
  rw [← map_mul, ← pow_add, ← pow_add, show 2 + (n-i) + (i-2) = n by omega,
    coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  rw [show (↑(i-2) : ℤ)+1 = (i : ℤ)-1 by omega, neg_eq_neg_one_mul, mul_pow,
    show (d : ℤ)^i = (d : ℤ)^2 * (d : ℤ)^(i-2) by rw [← pow_add, show 2+(i-2)=i by omega]]
  ring
