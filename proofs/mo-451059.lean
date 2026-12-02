import OMAStatements.S_mo_451059

open MeasureTheory Set Filter
open scoped Interval Topology

namespace FirstJumpGenerator

noncomputable section

theorem density_continuous (rate : ℝ) : Continuous (density rate) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)

theorem density_mass (rate t : ℝ) : (∫ s in 0..t, density rate s) = departed rate t := by
  have derivative (s : ℝ) :
      HasDerivAt (fun x : ℝ => -Real.exp (-(rate*x))) (density rate s) s := by
    have ds : HasDerivAt (fun x : ℝ => -(rate*x)) (-rate) s := by
      simpa only [id, neg_mul, mul_one] using (hasDerivAt_id s).const_mul (-rate)
    have composite := (Real.hasDerivAt_exp (-(rate*s))).comp s ds
    have e : HasDerivAt (fun x : ℝ => Real.exp (-(rate*x)))
        (Real.exp (-(rate*s)) * (-rate)) s := by
      simpa only [Function.comp_def] using composite
    have eq : -(Real.exp (-(rate*s)) * -rate) = density rate s := by
      simp [density,mul_comm]
    rw [← eq]
    exact e.neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
    ((density_continuous rate).intervalIntegrable _ _)]
  simp [departed,sub_eq_add_neg,add_comm]

theorem departed_nonnegative {rate t : ℝ} (hr : 0 ≤ rate) (ht : 0 ≤ t) : 0 ≤ departed rate t := by
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ht)))

theorem departed_upper (rate t : ℝ) : departed rate t ≤ rate*t := by
  have h := Real.add_one_le_exp (-(rate*t))
  unfold departed
  linarith

theorem density_nonnegative {rate : ℝ} (hr : 0 ≤ rate) (s : ℝ) : 0 ≤ density rate s :=
  mul_nonneg hr (Real.exp_pos _).le

theorem density_upper {rate s : ℝ} (hr : 0 ≤ rate) (hs : 0 ≤ s) : density rate s ≤ rate := by
  have expSmall : Real.exp (-(rate*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hs))
  simpa only [density, mul_one] using mul_le_mul_of_nonneg_left expSmall hr

theorem departure_linear_error (u : ℝ) (hu : 0 ≤ u) :
    |(1-Real.exp (-u))-u| ≤ u^2/2 := by
  have line : 1-Real.exp (-u) ≤ u := by simpa [departed] using departed_upper 1 u
  rw [abs_of_nonpos (sub_nonpos.mpr line)]
  have it : IntervalIntegrable (fun s => (1:ℝ)-density 1 s) volume 0 u :=
    (continuous_const.sub (density_continuous 1)).intervalIntegrable _ _
  have identity : (∫ s in 0..u, (1:ℝ)-density 1 s) = -(1-Real.exp (-u)-u) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) ((density_continuous 1).intervalIntegrable _ _),
      density_mass]
    simp [departed]
  rw [← identity]
  calc
    (∫ s in 0..u, (1:ℝ)-density 1 s) ≤ ∫ s in 0..u, s := by
      apply intervalIntegral.integral_mono_on hu it (continuous_id.intervalIntegrable _ _)
      intro s _
      simpa [density,departed] using departed_upper 1 s
    _ = u^2/2 := by simp [integral_id]

theorem interval_bound {t : ℝ} (ht : 0 ≤ t) (f g : ℝ → ℝ)
    (gi : IntervalIntegrable g volume 0 t) (dom : ∀ s ∈ Ioc 0 t, |f s| ≤ g s) :
    |∫ s in 0..t, f s| ≤ ∫ s in 0..t, g s := by
  simp_rw [← Real.norm_eq_abs] at dom ⊢
  exact intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall dom) gi

theorem integrate_remaining (t : ℝ) : (∫ s in 0..t, t-s) = t^2/2 := by
  rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => t) (g:=fun s : ℝ => s)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id]
  simp [smul_eq_mul]
  ring


end

end FirstJumpGenerator

open MeasureTheory Set Filter
open scoped Interval Topology

namespace FirstJumpGenerator

noncomputable section

section Estimates

variable {S : Type*} [MeasurableSpace S]

theorem average_bound (m : Model S) (x : S) (g : S → ℝ) (B : ℝ)
    (bound : ∀ y, |g y| ≤ B) : |average m x g| ≤ B := by
  let _ : IsProbabilityMeasure (m.jump x) := m.probability x
  rw [average, ← Real.norm_eq_abs]
  have h : ∀ᵐ y ∂m.jump x, ‖g y‖ ≤ B :=
    Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using bound y
  simpa using norm_integral_le_of_norm_le_const h

theorem measure_integrable (m : Model S) (x : S) (g : S → ℝ)
    (meas : Measurable g) (bound : ∀ y, |g y| ≤ m.amplitude) : Integrable g (m.jump x) := by
  let _ : IsProbabilityMeasure (m.jump x) := m.probability x
  apply Integrable.of_bound meas.aestronglyMeasurable m.amplitude
  exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using bound y

theorem initial_bound (m : Model S) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    |m.evolution t x-m.reward x| ≤ 2*m.amplitude*m.rate x*t := by
  let r := m.rate x
  let B := m.amplitude
  have r0 : 0 ≤ r := (m.rate_range x).1
  have expmass : Real.exp (-(r*t)) - 1 = -departed r t := by dsimp [departed]; ring
  have dep := departed_nonnegative r0 ht
  have int1 : |∫ s in 0..t, density r s * average m x (m.evolution (t-s))| ≤ departed r t*B := by
    have c : Continuous (fun s => density r s * B) := (density_continuous r).mul continuous_const
    have hi := c.intervalIntegrable (μ:=volume) 0 t
    have est := interval_bound ht (fun s => density r s * average m x (m.evolution (t-s)))
      (fun s => density r s * B) hi (fun s hs => by
        rw [abs_mul, abs_of_nonneg (density_nonnegative r0 s)]
        exact mul_le_mul_of_nonneg_left
          (average_bound m x _ B (m.evolution_bound (t-s))) (density_nonnegative r0 s))
    rwa [intervalIntegral.integral_mul_const, density_mass] at est
  have hold : |(Real.exp (-(r*t)) - 1)*m.reward x| ≤ departed r t * B := by
    rw [abs_mul, expmass, abs_neg, abs_of_nonneg dep]
    exact mul_le_mul_of_nonneg_left (m.reward_bound x) dep
  have expand : m.evolution t x - m.reward x =
      (Real.exp (-(r*t)) - 1)*m.reward x +
        ∫ s in 0..t, density r s * average m x (m.evolution (t-s)) := by
    rw [m.first_jump x t ht]
    dsimp [r, average]
    ring
  rw [expand]
  calc
    |(Real.exp (-(r*t))-1)*m.reward x + ∫ s in 0..t,
      density r s * average m x (m.evolution (t-s))| ≤
        departed r t*B + departed r t*B := (abs_add_le _ _).trans (add_le_add hold int1)
    _ ≤ 2*B*r*t := by
      have lin := mul_le_mul_of_nonneg_right (departed_upper r t) m.amplitude_nonnegative
      linarith

theorem expected_change (m : Model S) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    |average m x (m.evolution t)-average m x m.reward| ≤ 2*m.amplitude*m.ceiling*t := by
  rw [average, average, ← integral_sub
    (measure_integrable m x _ (m.evolution_measurable t) (m.evolution_bound t))
    (measure_integrable m x _ m.reward_measurable m.reward_bound)]
  change |average m x (fun y => m.evolution t y - m.reward y)| ≤ _
  apply average_bound
  intro y
  refine (initial_bound m y t ht).trans ?_
  have coeff : 0 ≤ 2*m.amplitude*t := mul_nonneg (mul_nonneg (by norm_num) m.amplitude_nonnegative) ht
  have rate := mul_le_mul_of_nonneg_left (m.rate_range y).2 coeff
  linarith

theorem local_remainder (m : Model S) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    |m.evolution t x - m.reward x - t*generator m x| ≤
      m.amplitude * ((m.rate x)^2 + m.rate x*m.ceiling) * t^2 := by
  let r := m.rate x
  let B := m.amplitude
  let K := m.ceiling
  let J := average m x m.reward
  let H := fun s => density r s * (average m x (m.evolution (t-s))-J)
  have r0 : 0 ≤ r := (m.rate_range x).1
  have K0 : 0 ≤ K := m.ceiling_nonnegative
  have B0 : 0 ≤ B := m.amplitude_nonnegative
  have hb : |∫ s in 0..t, H s| ≤ B*r*K*t^2 := by
    have c0 : Continuous (fun s : ℝ => (r*(2*B*K))*(t-s)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have estimate := interval_bound ht H _ (c0.intervalIntegrable (μ:=volume) 0 t)
      (fun s hs => by
        have nonneg : 0 ≤ 2*B*K*(t-s) := mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
        rw [show H s = density r s * (average m x (m.evolution (t-s))-J) from rfl,
          abs_mul, abs_of_nonneg (density_nonnegative r0 s)]
        calc
          density r s * |average m x (m.evolution (t-s))-J| ≤
              density r s * (2*B*K*(t-s)) :=
            mul_le_mul_of_nonneg_left (expected_change m x (t-s) (sub_nonneg.mpr hs.2))
              (density_nonnegative r0 s)
          _ ≤ r * (2*B*K*(t-s)) :=
            mul_le_mul_of_nonneg_right (density_upper r0 hs.1.le) nonneg
          _ = _ := by ring)
    rw [intervalIntegral.integral_const_mul, integrate_remaining] at estimate
    exact estimate.trans_eq (by ring)
  have addend : |J-m.reward x| ≤ 2*B := by
    refine (abs_sub _ _).trans ?_
    linarith [average_bound m x _ B m.reward_bound, m.reward_bound x]
  have holding : |departed r t - r*t| ≤ (r*t)^2/2 := departure_linear_error _ (mul_nonneg r0 ht)
  have second : |(departed r t-r*t)*(J-m.reward x)| ≤ (r*t)^2/2*(2*B) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right holding (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left addend (by positivity))
  have hrewrite : (∫ s in 0..t,H s) =
      (∫ s in 0..t, density r s * average m x (m.evolution (t-s))) - departed r t*J := by
    simp only [H, mul_sub]
    have c : Continuous (fun s => density r s * J) := (density_continuous r).mul continuous_const
    have hi := c.intervalIntegrable (μ:=volume) 0 t
    have he : IntervalIntegrable (fun s => density r s * average m x (m.evolution (t-s)))
        volume 0 t := m.time_integrable x t ht
    rw [intervalIntegral.integral_sub he hi, intervalIntegral.integral_mul_const, density_mass]
  have decompose : m.evolution t x - m.reward x - t*generator m x =
      (departed r t-r*t)*(J-m.reward x) + ∫ s in 0..t,H s := by
    rw [m.first_jump x t ht, hrewrite]
    dsimp [generator, r, J, average, departed]
    ring
  rw [decompose]
  calc
    |(departed r t-r*t)*(J-m.reward x) + ∫ s in 0..t,H s| ≤
        (r*t)^2/2*(2*B) + B*r*K*t^2 := (abs_add_le _ _).trans (add_le_add second hb)
    _ = _ := by dsimp [B,r,K]; ring

theorem uniform_remainder (m : Model S) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    |m.evolution t x - m.reward x - t*generator m x| ≤ 2*m.amplitude*m.ceiling^2*t^2 := by
  obtain ⟨pos,le⟩ := m.rate_range x
  have sq := pow_le_pow_left₀ pos le 2
  have cross := mul_le_mul_of_nonneg_right le m.ceiling_nonnegative
  have rwBound : (m.rate x)^2 + m.rate x*m.ceiling ≤ 2*m.ceiling^2 := by nlinarith
  have weighted := mul_le_mul_of_nonneg_left rwBound
    (mul_nonneg m.amplitude_nonnegative (sq_nonneg t))
  exact (local_remainder m x t ht).trans (by linarith [weighted])

theorem slope_bound (m : Model S) (x : S) (t : ℝ) (ht : 0 < t) :
    |(m.evolution t x - m.reward x)/t - generator m x| ≤ 2*m.amplitude*m.ceiling^2*t := by
  have identity : (m.evolution t x-m.reward x)/t - generator m x =
      (m.evolution t x-m.reward x-t*generator m x)/t := by
    field_simp [ht.ne']
  rw [identity, abs_div, abs_of_pos ht]
  apply (div_le_iff₀ ht).2
  linarith [uniform_remainder m x t ht.le]

theorem generator_right_limit (m : Model S) (x : S) :
    Tendsto (fun t => (m.evolution t x-m.reward x)/t) (𝓝[>] (0:ℝ)) (𝓝 (generator m x)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (g := fun t => 2*m.amplitude*m.ceiling^2*t)
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Real.dist_eq] using slope_bound m x t ht
  · have cont : Continuous (fun t : ℝ => 2*m.amplitude*m.ceiling^2*t) :=
      continuous_const.mul continuous_id
    have h := (cont.continuousAt (x := (0 : ℝ))).tendsto
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [mul_zero] using h)


end Estimates

end

end FirstJumpGenerator

open FirstJumpGenerator in
theorem OMA.solution : type_of% @OMA.S_mo_451059.main :=
  fun _ _ m => ⟨local_remainder m, slope_bound m, generator_right_limit m⟩
