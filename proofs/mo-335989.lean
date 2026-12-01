import OMAStatements.S_mo_335989
import Mathlib

open OMA.S_mo_335989 Filter
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_335989.main := by
  classical
  intro L K _ _ block hb B c α hα x hx
  have obj (z : Fin K → ℝ) (hz : ∀ j, 0 < z j) : objective (blockMatrix block) B c α z = (L : ℝ) + α * ∑ i, (B.mulVec z i - c i)^2 := by
    have hn (i : Fin L) : (blockMatrix block).mulVec z i ≠ 0 := by
      apply ne_of_gt
      change 0 < ∑ j, (if block j = i then (1 : ℝ) else 0) * z j
      apply Finset.sum_pos'
      · intro j _
        split <;> simp [le_of_lt (hz j)]
      · obtain ⟨j, hj⟩ := hb i
        exact ⟨j, Finset.mem_univ _, by simp [hj, hz]⟩
    simp [objective, hn]
  constructor
  · intro h j
    let v (t : ℝ) : Fin K → ℝ := fun k => x k + if k = j then t else 0
    have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, 0 < v t k := by
      apply eventually_all.mpr
      intro k
      by_cases hk : k = j
      · simp only [v, if_pos hk]
        exact continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id) (by simpa using hx k)
      · simp [v, hk, hx]
    have bv (t : ℝ) (i : Fin L) : B.mulVec (v t) i = B.mulVec x i + B i j * t := by
      change ∑ k, B i k * (x k + if k = j then t else 0) = (∑ k, B i k * x k) + _
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    let f := fun t : ℝ => ∑ i, ((B.mulVec x i - c i) + B i j * t)^2
    have hm : IsLocalMin f 0 := by
      filter_upwards [hv] with t ht
      have H := h (v t) ht
      rw [obj x hx, obj _ ht] at H
      have H' := (mul_le_mul_iff_right₀ hα).mp (le_of_add_le_add_left H)
      simpa [f, bv, add_sub_right_comm] using H'
    have hd : HasDerivAt f (∑ i, 2 * (B.mulVec x i - c i) * B i j) 0 := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (B i j)).const_add (B.mulVec x i - c i)).fun_pow 2
    have H := hm.hasDerivAt_eq_zero hd
    simp_rw [mul_assoc, mul_comm (B.mulVec x _ - c _) (B _ j)] at H
    rw [← Finset.mul_sum] at H
    linarith
  · intro h y hy
    rw [obj _ hx, obj _ hy]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hα.le
    let d := y - x
    have hz : ∑ i, B.mulVec d i * (B.mulVec x i - c i) = 0 := by
      change ∑ i, (∑ j, B i j * d j) * (B.mulVec x i - c i) = 0
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [mul_right_comm (B _ j) (d j), ← Finset.sum_mul, h, zero_mul]
    have he (i : Fin L) : (B.mulVec y i - c i)^2 = (B.mulVec x i - c i)^2 + 2 * (B.mulVec d i * (B.mulVec x i - c i)) + (B.mulVec d i)^2 := by
      simp only [d, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
