import OMAStatements.S_mo_229297
import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n hn X _ _ hid p hp hmoment δ t hδ ht
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn' _
  let F := fun ω => (n : ℝ)⁻¹ * ∑ i, |X i ω| ^ p
  have hi : Integrable F μ := (integrable_finsetSum _ (fun i _ => hmoment i)).const_mul _
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := F) (Filter.Eventually.of_forall (fun ω => by dsimp [F]; positivity)) hi ((t * (n : ℝ) ^ δ) ^ p)
  have hsub : {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ)|} ⊆ {ω | (t * (n : ℝ) ^ δ) ^ p ≤ F ω} := by
    intro ω hw
    change t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ)| at hw
    rw [Real.rpow_add hn', Real.rpow_one, abs_div, abs_of_pos (mul_pos hn' hd), le_div_iff₀ (mul_pos hn' hd)] at hw
    have hsum := Finset.abs_sum_le_sum_abs (fun i => X i ω) Finset.univ
    have hav : t * (n : ℝ) ^ δ ≤ (n : ℝ)⁻¹ * ∑ i, |X i ω| := by
      rw [← div_eq_inv_mul, le_div_iff₀ hn']; nlinarith
    have hJ := (convexOn_pow (𝕜 := ℝ) p).map_sum_le (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := fun i => |X i ω|) (fun _ _ => inv_nonneg.mpr hn'.le) (by simp [hn'.ne']) (fun i _ => Set.mem_Ici.mpr (abs_nonneg (X i ω)))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    exact (pow_le_pow_left₀ (mul_pos ht hd).le hav p).trans hJ
  have hI : (∫ ω, F ω ∂μ) = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ := by
    dsimp [F]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hmoment i)]
    have hEq (i : Fin n) : (∫ ω, |X i ω| ^ p ∂μ) = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ := ((hid i ⟨0, hn⟩).comp (u := fun x : ℝ => |x| ^ p) (by fun_prop)).integral_eq
    simp [hEq, hn'.ne']
  apply (le_div_iff₀ (pow_pos (mul_pos ht hd) p)).mpr
  rw [mul_comm, ← hI]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg (mul_pos ht hd).le p)).trans hM
