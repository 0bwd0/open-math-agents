import OMAStatements.S_mo_312208

open Polynomial OMA.S_mo_312208

namespace OMA.X_mo_312208

lemma res_discr (a b c d e : ℂ) :
    (res a b c d e).discr =
      (-c)^2 * (b*d - 4*a*e)^2 -
      4 * (b*d - 4*a*e)^3 -
      4 * (-c)^3 * (4*a*c*e - a*d^2 - b^2*e) -
      27 * (4*a*c*e - a*d^2 - b^2*e)^2 +
      18 * (-c) * (b*d - 4*a*e) * (4*a*c*e - a*d^2 - b^2*e) := by
  have hd : (res a b c d e).degree = 3 := by
    unfold res
    compute_degree <;> norm_num
  rw [discr_of_degree_eq_three hd]
  have hc : (res a b c d e).coeff 0 = 4*a*c*e - a*d^2 - b^2*e := by
    simp [res, coeff_X_pow, coeff_mul_X, ← C_pow, -map_pow]
  have hc₁ : (res a b c d e).coeff 1 = b*d - 4*a*e := by
    simp [res, coeff_X_pow, coeff_mul_X, ← C_pow, -map_pow]
  have hc₂ : (res a b c d e).coeff 2 = -c := by
    simp [res, coeff_X_pow, coeff_mul_X, ← C_pow, -map_pow]
  have hc₃ : (res a b c d e).coeff 3 = 1 := by
    simp [res, coeff_X_pow, coeff_mul_X, ← C_pow, -map_pow]
  rw [hc, hc₁, hc₂, hc₃]
  ring

end OMA.X_mo_312208

open OMA.X_mo_312208

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a x y z t
  rw [res_discr]
  let u := a * (x*y + z*t)
  let v := a * (x*z + y*t)
  let w := a * (x*t + y*z)
  have hsum : a * (x*y + x*z + x*t + y*z + y*t + z*t) = u + v + w := by
    dsimp [u,v,w]
    ring
  have hpair : (-a * (x+y+z+t)) * (-a * (x*y*z+x*y*t+x*z*t+y*z*t)) -
      4*a*(a*(x*y*z*t)) = u*v + u*w + v*w := by
    dsimp [u,v,w]
    ring
  have hprod : 4*a*(a*(x*y+x*z+x*t+y*z+y*t+z*t))*(a*(x*y*z*t)) -
      a * (-a * (x*y*z+x*y*t+x*z*t+y*z*t))^2 -
      (-a * (x+y+z+t))^2 * (a*(x*y*z*t)) = -(u*v*w) := by
    dsimp [u,v,w]
    ring
  rw [hprod, hpair, hsum]
  calc
    _ = ((u-v)*(u-w)*(v-w))^2 := by ring
    _ = _ := by
      have huv : u-v = a*(x-t)*(y-z) := by dsimp [u,v]; ring
      have huw : u-w = a*(x-z)*(y-t) := by dsimp [u,w]; ring
      have hvw : v-w = a*(x-y)*(z-t) := by dsimp [v,w]; ring
      rw [huv, huw, hvw]
      simp only [mul_pow]
      ring
