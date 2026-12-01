import OMAStatements.S_mo_94568

noncomputable section

namespace OMA.SmallParameter

open OMA.S_mo_94568

open Real MeasureTheory Set Metric
open scoped Topology

def peak (ε t : ℝ) : ℝ := 2 * max 0 (2 - |t|) / (ε + |t|)

theorem peak_cont {ε : ℝ} (hε : 0 < ε) : Continuous (peak ε) := by
  unfold peak
  exact (by fun_prop : Continuous fun t : ℝ => 2 * max 0 (2 - |t|)).div
    (by fun_prop) (fun t => ne_of_gt (by positivity))

theorem peak_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ peak ε t := by
  unfold peak
  positivity

theorem peak_off (ε t : ℝ) (ht : 2 ≤ |t|) : peak ε t = 0 := by
  simp [peak, max_eq_left (sub_nonpos.mpr ht)]

theorem peak_support (ε : ℝ) : Function.support (peak ε) ⊆ Ioc (-2) 2 := by
  intro x hx
  contrapose! hx
  change ¬ peak ε x ≠ 0
  apply not_not_intro
  apply peak_off
  by_contra! ha
  exact hx ⟨(abs_lt.mp ha).1, (abs_lt.mp ha).2.le⟩

theorem peak_int {ε : ℝ} (he : 0 < ε) : Integrable (peak ε) :=
  (peak_cont he).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc (fun x hx => by
      apply peak_off
      by_contra! ha
      exact hx ⟨(abs_lt.mp ha).1.le, (abs_lt.mp ha).2.le⟩))

theorem inv_bound {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    (sqrt (t^2+ε^2))⁻¹ ≤ 1 + peak ε t := by
  let D := sqrt (t^2+ε^2)
  have d0 : 0 < D := Real.sqrt_pos.2 (by positivity)
  have ds : D^2 = t^2+ε^2 := Real.sq_sqrt (by positivity)
  have et : ε ≤ D := by nlinarith [sq_nonneg t]
  have at' : |t| ≤ D := by nlinarith [sq_abs t, sq_nonneg ε, abs_nonneg t]
  by_cases ht : 1 ≤ |t|
  · have i : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ht.trans at')
    exact i.trans (le_add_of_nonneg_right (peak_nonneg he _))
  · have h : 1 ≤ max 0 (2 - |t|) := le_max_of_le_right (by linarith)
    have hden : 0 < ε + |t| := by positivity
    have b : D⁻¹ ≤ peak ε t := by
      unfold peak
      rw [inv_eq_one_div, div_le_div_iff₀ d0 hden]
      nlinarith [mul_le_mul_of_nonneg_right h d0.le]
    exact b.trans (le_add_of_nonneg_left zero_le_one)

theorem peak_integral {ε : ℝ} (he : 0 < ε) :
    (∫ t, peak ε t) ≤ 8 * (log (2+ε) - log ε) := by
  have hc := peak_cont he
  have heven : (∫ t in (-2:ℝ)..0, peak ε t) = ∫ t in (0:ℝ)..2, peak ε t := by
    simpa [peak, abs_neg] using
      (intervalIntegral.integral_comp_neg (f := peak ε) (a := (0:ℝ)) (b := 2)).symm
  have hle : (∫ t in (0:ℝ)..2, peak ε t) ≤ ∫ t in (0:ℝ)..2, 4 * (t+ε)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      linarith [ht.1]
    · intro t ht
      rw [peak, abs_of_nonneg ht.1, add_comm ε, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (add_nonneg ht.1 he.le))
      have hmax : max 0 (2-t) ≤ 2 := max_le (by norm_num) (by linarith [ht.1])
      linarith
  have heval : (∫ t in (0:ℝ)..2, 4 * (t+ε)⁻¹) = 4 * (log (2+ε) - log ε) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹) ε, zero_add,
      integral_inv_of_pos he (by positivity), log_div (by positivity) he.ne']
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (peak_support ε),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ))
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), heven]
  linarith

theorem plane_peak_int {ε : ℝ} (he : 0 < ε) (β : ℝ) :
    Integrable (fun u : ℂ => peak ε (‖u‖^2-β)) := by
  apply ((peak_cont he).comp (by fun_prop)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (|β|+3))
  intro x hx
  apply peak_off
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  apply le_trans _ (le_abs_self _)
  nlinarith [abs_nonneg β, le_abs_self β, sq_nonneg (‖x‖-1)]

theorem plane_peak_bound {ε : ℝ} (he : 0 < ε) (β : ℝ) :
    (∫ u : ℂ, peak ε (‖u‖^2-β)) ≤
      volume.real (ball (0:ℂ) 1) * (8 * (log (2+ε)-log ε)) := by
  let f (x : ℝ) := peak ε (x-β)
  have hz := integral_comp_rpow_Ioi (fun x : ℝ => f x) (p := (2:ℝ)) (by norm_num)
  norm_num [smul_eq_mul, Real.rpow_two] at hz
  have heq : (∫ u : ℂ, f (‖u‖^2)) = volume.real (ball (0:ℂ) 1) * ∫ t in Ioi (0:ℝ), f t := by
    rw [integral_fun_norm_addHaar volume (fun r : ℝ => f (r^2))]
    norm_num [Complex.finrank_real_complex, smul_eq_mul, nsmul_eq_mul]
    simp_rw [mul_assoc (2:ℝ)] at hz
    rw [integral_const_mul] at hz
    rw [← hz]
    ring
  rw [show (fun u : ℂ => peak ε (‖u‖^2-β)) = (fun u : ℂ => f (‖u‖^2)) from rfl, heq]
  apply mul_le_mul_of_nonneg_left _ (measureReal_nonneg)
  calc
    _ ≤ ∫ t, f t := by
      apply setIntegral_le_integral
      · simpa [f] using (peak_int he).comp_sub_right β
      · exact Filter.Eventually.of_forall fun x => peak_nonneg he _
    _ = ∫ t, peak ε t := integral_sub_right_eq_self (peak ε) β
    _ ≤ _ := peak_integral he

def weight {E : Type*} [NormedAddCommGroup E] (d : ℕ) (x : E) : ℝ :=
  ((1+‖x‖^2)^d)⁻¹

theorem weight_nneg {E : Type*} [NormedAddCommGroup E] (d : ℕ) (x : E) :
    0 ≤ weight d x := by unfold weight; positivity

theorem weight_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℕ} (hd : Module.finrank ℝ E < 2*d) :
    Integrable (weight (E := E) d) μ := by
  have hh : (Module.finrank ℝ E : ℝ) < 2 * (d:ℝ) := by exact_mod_cast hd
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := μ) hh
  convert hi using 1
  funext x
  simp [weight, show -(2*(d:ℝ))/2 = -(d:ℝ) by ring, Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2)]

theorem decay_le_max {n : ℕ} (w : Space n) :
    ((1+lengthSq w)^(n+2))⁻¹ ≤ weight (n+2) w := by
  unfold lengthSq weight
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  dsimp only [Prod.norm_def]
  rcases le_total ‖w.1‖ ‖w.2‖ with h|h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖w.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖w.2‖]

theorem decay_le_first {n : ℕ} (w : Space n) :
    ((1+lengthSq w)^(n+2))⁻¹ ≤ weight (n+2) w.1 := by
  unfold lengthSq weight
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith [sq_nonneg ‖w.2‖]

theorem bound {n : ℕ} {ε : ℝ} (he : 0 < ε) (α : ℝ) (z : Space n) :
    Integrable (kernel ε α z) (spaceVolume n) ∧
    (∫ w, kernel ε α z w ∂spaceVolume n) ≤
      (∫ w : Space n, weight (n+2) w ∂spaceVolume n) +
      (∫ v : V n, weight (n+2) v) *
        (volume.real (ball (0:ℂ) 1) * (8 * (log (2+ε)-log ε))) := by
  have hd : Module.finrank ℝ (Space n) < 2*(n+2) := by
    simp [Space, V, Module.finrank_prod, Complex.finrank_real_complex]
  have hc : Module.finrank ℝ (V n) < 2*(n+2) := by simp [V]; omega
  let J (w : Space n) := weight (n+2) (w-z)
  let j (v : V n) := weight (n+2) (v-z.1)
  let P := volume.real (ball (0:ℂ) 1) * (8 * (log (2+ε)-log ε))
  have IJ : Integrable J (spaceVolume n) := (weight_int (μ := spaceVolume n) hd).comp_sub_right z
  have Ij : Integrable j := (weight_int (μ := volume) hc).comp_sub_right z.1
  have Integ : Integrable (kernel ε α z) (spaceVolume n) := by
    apply (IJ.const_mul ε⁻¹).mono'
    · unfold kernel lengthSq
      fun_prop
    · refine Filter.Eventually.of_forall fun w => ?_
      have hden : ε ≤ sqrt ((α-lengthSq w)^2+ε^2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (α-lengthSq w)])
      have hpos : 0 ≤ ((1+lengthSq (w-z))^(n+2))⁻¹ := by unfold lengthSq; positivity
      rw [Real.norm_eq_abs, kernel, abs_of_nonneg (mul_nonneg (by positivity) hpos)]
      exact mul_le_mul (inv_anti₀ he hden) (decay_le_max _) hpos (by positivity)
  refine ⟨Integ, ?_⟩
  have ha (v : V n) (u : ℂ) : kernel ε α z (v,u) ≤
      J (v,u) + j v * peak ε (‖u‖^2-(α-‖v‖^2)) := by
    let t := ‖u‖^2-(α-‖v‖^2)
    let d := ((1+lengthSq ((v,u)-z))^(n+2))⁻¹
    have dpos : 0 ≤ d := by dsimp [d, lengthSq]; positivity
    have h1 : d ≤ J (v,u) := decay_le_max _
    have h2 : d ≤ j v := decay_le_first ((v,u)-z)
    have eq : (α-lengthSq (v,u))^2 = t^2 := by dsimp [lengthSq,t]; ring
    change (sqrt ((α-lengthSq (v,u))^2+ε^2))⁻¹ * d ≤ _
    rw [eq]
    calc
      _ ≤ (1+peak ε t)*d := mul_le_mul_of_nonneg_right (inv_bound he t) dpos
      _ = d + d * peak ε t := by ring
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_right h2 (peak_nonneg he _))
  have houter : (∫ w, kernel ε α z w ∂spaceVolume n) ≤ ∫ v, ((∫ u, J (v,u)) + j v * P) := by
    rw [integral_prod _ Integ]
    apply integral_mono_ae Integ.integral_prod_left (IJ.integral_prod_left.add (Ij.mul_const P))
    filter_upwards [IJ.prod_right_ae, Integ.prod_right_ae] with v hv hf
    let β := α-‖v‖^2
    calc
      _ ≤ ∫ u, (J (v,u) + j v * peak ε (‖u‖^2-β)) :=
        integral_mono hf (hv.add ((plane_peak_int he β).const_mul _)) (ha v)
      _ = (∫ u, J (v,u)) + j v * ∫ u : ℂ, peak ε (‖u‖^2-β) := by
        rw [integral_add hv ((plane_peak_int he β).const_mul _), integral_const_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (plane_peak_bound he β)
        (weight_nneg _ _))
  rw [integral_add IJ.integral_prod_left (Ij.mul_const P), integral_mul_const,
    ← integral_prod J IJ] at houter
  simpa [J, j, P, integral_sub_right_eq_self] using houter

theorem uniform (n : ℕ) : ∃ C > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (α : ℝ) (z : Space n), Integrable (kernel ε α z) (spaceVolume n) ∧ (∫ w, kernel ε α z w ∂spaceVolume n) ≤ C * |log ε| := by
  let X := ∫ w : Space n, weight (n+2) w ∂spaceVolume n
  let Y := (∫ v : V n, weight (n+2) v) * volume.real (ball (0:ℂ) 1) * 8
  have hx : 0 ≤ X := integral_nonneg (weight_nneg _)
  have hy : 0 ≤ Y := mul_nonneg (mul_nonneg (integral_nonneg (weight_nneg _)) measureReal_nonneg) (by norm_num)
  have hl : 0 ≤ log 3 := Real.log_nonneg (by norm_num)
  refine ⟨1+X+Y*(log 3+1), by positivity, exp (-1), exp_pos _, ?_⟩
  intro ε he hsmall α z
  obtain ⟨hi,hb⟩ := bound he α z
  refine ⟨hi, hb.trans ?_⟩
  have hs : log ε ≤ -1 := by simpa using Real.log_le_log he hsmall
  have he1 : ε ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have ha : log (2+ε) ≤ log 3 := Real.log_le_log (by positivity) (by linarith)
  rw [abs_of_neg (by linarith : log ε < 0)]
  change X + _ ≤ _
  calc
    _ = X + Y * (log (2+ε)-log ε) := by dsimp [Y]; ring
    _ ≤ X + Y * (log 3-log ε) := by gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg hx (show 0 ≤ -log ε-1 by linarith),
        mul_nonneg (mul_nonneg hy hl) (show 0 ≤ -log ε-1 by linarith)]

end OMA.SmallParameter

end

theorem OMA.solution : type_of% @OMA.S_mo_94568.main := by
  exact OMA.SmallParameter.uniform
