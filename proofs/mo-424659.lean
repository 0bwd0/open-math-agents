import OMAStatements.S_mo_424659
import Mathlib
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN γ p q s a b hγ hs hp hp' hq hqs r hr hrec
  have hN' : (2 : ℝ) < N := by exact_mod_cast hN
  have hs2 : 2 < s := by
    dsimp [s]; apply (lt_div_iff₀ (by linarith : 0 < (N:ℝ)-2)).2; linarith
  have ha : 1 < a := by dsimp [a]; linarith
  have ha0 : 0 < a := by linarith
  have hd : 0 < a-1 := by linarith
  have hqs' : q < s := lt_of_lt_of_le hqs (min_le_right _ _)
  have hab : a * (q-2) = b * (a-1) := by dsimp [b]; field_simp
  have hsb : 0 < s - b := by
    have H := mul_pos ha0 (sub_pos.mpr hqs')
    have H' : s = 2*a := by dsimp [a]; ring
    apply sub_pos.mpr
    apply (mul_lt_mul_iff_left₀ hd).mp
    nlinarith only [H, H', hab]
  have form (k : ℕ) : r k = (s-b)*a^k+b := by
    induction k with
    | zero => simp [hr]
    | succ k ih => rw [hrec, ih, pow_succ]; nlinarith only [hab]
  have gs (k : ℕ) : (∑ i ∈ Finset.range k, a ^ (i+1)) = a * (a^k-1)/(a-1) := by
    apply (eq_div_iff hd.ne').2
    simp_rw [pow_succ, mul_comm _ a]
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul]
  refine ⟨gs, ?_, ?_⟩
  · exact (tendsto_atTop_add_const_right atTop b ((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop hsb)).congr' (Eventually.of_forall fun k => (form k).symm)
  have hz : Tendsto (fun k : ℕ => (a⁻¹)^k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)
  have hden : Tendsto (fun k : ℕ => r k / a^k) atTop (𝓝 (s-b)) := by
    have H := (tendsto_const_nhds (x := s-b)).add (hz.const_mul b)
    simp only [mul_zero, add_zero] at H
    apply H.congr'
    filter_upwards with k
    rw [form, inv_pow]; field_simp
  have hnum : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, a^(i+1)) / a^k) atTop (𝓝 (a/(a-1))) := by
    have H := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul (a/(a-1))
    simp only [sub_zero, mul_one] at H
    apply H.congr'
    filter_upwards with k
    rw [gs, inv_pow]; field_simp
  constructor
  · apply (hnum.div hden hsb.ne').congr'
    filter_upwards with k
    change (_ / a^k) / (r k / a^k) = _
    rw [div_div_div_cancel_right₀ (pow_ne_zero k ha0.ne')]
  · apply ((tendsto_const_nhds (x := s)).div hden hsb.ne').congr'
    filter_upwards with k
    change s / (r k / a^k) = a^k * r 0 / r k
    rw [hr, div_div_eq_mul_div, mul_comm s]
