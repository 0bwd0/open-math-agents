import OMAStatements.S_mo_162982
import Mathlib

open MeasureTheory Set

private lemma ibp_left {f f' : ℝ → ℝ}
    (hf' : ∀ u v : ℝ, IntervalIntegrable f' volume u v ∧ (∫ y in u..v, f' y) = f v - f u)
    {a x : ℝ} (hax : a ≤ x) :
    (∫ y in a..x, f' y * (y - a)) = ∫ t in (0 : ℝ)..(x - a), (f x - f (x - t)) := by
  have hint_f' : IntegrableOn f' (Ioc a x) volume := (hf' a x).1.1
  have h_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a x) volume :=
    integrableOn_const (by simp)
  have hint_prod : Integrable (Function.uncurry fun y z : ℝ => if z ≤ y then f' y else 0)
      ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x))) := by
    have h1 : Integrable (fun p : ℝ × ℝ => f' p.1 * (1 : ℝ))
        ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x))) :=
      hint_f'.integrable.mul_prod h_one.integrable
    have h2 : Integrable (fun p : ℝ × ℝ => f' p.1)
        ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x))) := by
      simpa using h1
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    refine (h2.indicator hs).congr (ae_of_all _ fun ⟨y, z⟩ => ?_)
    simp [Set.indicator]
  have hswap := integral_integral_swap hint_prod
  have hLHS : (∫ y in a..x, f' y * (y - a)) =
      ∫ y in Ioc a x, ∫ z in Ioc a x, (if z ≤ y then f' y else 0) := by
    rw [intervalIntegral.integral_of_le hax]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have h_ind : (fun z => if z ≤ y then f' y else 0) =
        (Iic y).indicator (fun _ => f' y) := by
      ext z; simp [Set.indicator]
    rw [h_ind, setIntegral_indicator measurableSet_Iic,
      show Ioc a x ∩ Iic y = Ioc a y by
        ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hy.2⟩, h.2⟩⟩,
      setIntegral_const, Real.volume_real_Ioc_of_le hy.1.le, smul_eq_mul, mul_comm]
  have hRHS : (∫ z in Ioc a x, ∫ y in Ioc a x, (if z ≤ y then f' y else 0)) =
      ∫ z in Ioc a x, (f x - f z) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    have h_ind : (fun y => if z ≤ y then f' y else 0) = (Ici z).indicator f' := by
      ext y; simp [Set.indicator]
    rw [h_ind, setIntegral_indicator measurableSet_Ici,
      show Ioc a x ∩ Ici z = Icc z x by
        ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hz.1.trans_le h.1, h.2⟩, h.1⟩⟩,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hz.2, (hf' z x).2]
  rw [hLHS, hswap, hRHS, ← intervalIntegral.integral_of_le hax]
  have h := intervalIntegral.integral_comp_sub_left (fun t => f x - f t) x (a := 0) (b := x - a)
  simp only [sub_zero, sub_sub_cancel] at h
  exact h.symm

private lemma ibp_right {f f' : ℝ → ℝ}
    (hf' : ∀ u v : ℝ, IntervalIntegrable f' volume u v ∧ (∫ y in u..v, f' y) = f v - f u)
    {x c : ℝ} (hxc : x ≤ c) :
    (∫ y in x..c, f' y * (c - y)) = ∫ t in (0 : ℝ)..(c - x), (f (x + t) - f x) := by
  let g : ℝ → ℝ := fun u => f (-u)
  let g' : ℝ → ℝ := fun u => -f' (-u)
  have hg' : ∀ u v : ℝ, IntervalIntegrable g' volume u v ∧ (∫ y in u..v, g' y) = g v - g u := by
    intro u v
    constructor
    · have h0 := ((hf' (0 - v) (0 - u)).1.comp_sub_left 0).neg
      simp only [zero_sub, neg_neg] at h0
      exact h0.symm
    · simp only [g', g, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
        (hf' (-v) (-u)).2]
      ring
  have hibp := ibp_left hg' (neg_le_neg hxc)
  have h1 : (∫ y in x..c, f' y * (c - y)) = -∫ u in (-c)..(-x), g' u * (u - (-c)) := by
    have h := intervalIntegral.integral_comp_neg (fun y => f' y * (c - y)) (a := -c) (b := -x)
    simp only [neg_neg] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [g']
    ring
  rw [h1, hibp, show -x - -c = c - x by ring, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [g]
  ring_nf

private noncomputable def zygG (f : ℝ → ℝ) (x u : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..u, (f (x + t) - f x)) / u ^ 2

private noncomputable def zygH (f : ℝ → ℝ) (x u : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..u, (f x - f (x - t))) / u ^ 2

private lemma log_inv_mono {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    (Real.log (1 / v)) ^ α ≤ (Real.log (1 / u)) ^ α := by
  have h1v : 1 < 1 / v := (one_lt_div (hu.trans_le huv)).mpr hv
  have hlogv : 0 < Real.log (1 / v) := Real.log_pos h1v
  have hle : Real.log (1 / v) ≤ Real.log (1 / u) :=
    Real.log_le_log (zero_lt_one.trans h1v) (one_div_le_one_div_of_le hu huv)
  exact Real.rpow_le_rpow hlogv.le hle hα.le

private lemma zygH_sub_zygG_bound {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hzyg : ∀ x δ : ℝ, |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ C * (|δ| / (Real.log (1 / |δ|)) ^ α))
    (x : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    |zygH f x u - zygG f x u| ≤ (C / 2) / (Real.log (1 / u)) ^ α := by
  have hi1 : IntervalIntegrable (fun t => f x - f (x - t)) volume 0 u :=
    (continuous_const.sub (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 u
  have hi2 : IntervalIntegrable (fun t => f (x + t) - f x) volume 0 u :=
    ((hf.comp (continuous_const.add continuous_id)).sub continuous_const).intervalIntegrable 0 u
  have hdiff : zygH f x u - zygG f x u =
      (∫ t in (0 : ℝ)..u, (2 * f x - f (x + t) - f (x - t))) / u ^ 2 := by
    simp only [zygH, zygG, ← sub_div, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos hu0)]
  have hnorm : |∫ t in (0 : ℝ)..u, (2 * f x - f (x + t) - f (x - t))| ≤
      ∫ t in (0 : ℝ)..u, C * (t / (Real.log (1 / u)) ^ α) := by
    calc |∫ t in (0 : ℝ)..u, (2 * f x - f (x + t) - f (x - t))|
        ≤ ∫ t in (0 : ℝ)..u, |2 * f x - f (x + t) - f (x - t)| :=
          intervalIntegral.abs_integral_le_integral_abs hu0.le
      _ ≤ ∫ t in (0 : ℝ)..u, C * (t / (Real.log (1 / u)) ^ α) := by
          refine intervalIntegral.integral_mono_on hu0.le ?_ ?_ fun t ht => ?_
          · exact (continuous_abs.comp (by fun_prop)).intervalIntegrable 0 u
          · exact (continuous_const.mul (continuous_id.div_const _)).intervalIntegrable 0 u
          · rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · simp only [add_zero, sub_zero, zero_div, mul_zero]
              rw [show 2 * f x - f x - f x = 0 by ring, abs_zero]
            · have h_abs : |2 * f x - f (x + t) - f (x - t)| = |f (x + t) + f (x - t) - 2 * f x| := by
                rw [← abs_neg]; ring_nf
              rw [h_abs]
              have ht1 : |t| < 1 := by rw [abs_of_pos ht0]; exact ht.2.trans_lt hu1
              have hz := hzyg x t ht1
              rw [abs_of_pos ht0] at hz
              refine hz.trans (mul_le_mul_of_nonneg_left ?_ hC)
              have hlog_pos : 0 < (Real.log (1 / u)) ^ α :=
                Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hu0).mpr hu1)) α
              exact div_le_div_of_nonneg_left ht0.le hlog_pos (log_inv_mono hα ht0 ht.2 hu1)
  have hint_rhs : (∫ t in (0 : ℝ)..u, C * (t / (Real.log (1 / u)) ^ α)) =
      (C * (u ^ 2 / 2)) / (Real.log (1 / u)) ^ α := by
    simp only [div_eq_mul_inv, ← mul_assoc]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hint_rhs] at hnorm
  calc |∫ t in (0 : ℝ)..u, (2 * f x - f (x + t) - f (x - t))| / u ^ 2
      ≤ ((C * (u ^ 2 / 2)) / (Real.log (1 / u)) ^ α) / u ^ 2 :=
        div_le_div_of_nonneg_right hnorm (sq_nonneg u)
    _ = (C / 2) / (Real.log (1 / u)) ^ α := by
        field_simp [hu0.ne']

private lemma zygG_deriv_bound {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hzyg : ∀ x δ : ℝ, |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ C * (|δ| / (Real.log (1 / |δ|)) ^ α))
    (x : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (zygG f x)
      ((2 / u) * ((f (x + u) - f x) / (2 * u) - zygG f x u)) u ∧
    |(2 / u) * ((f (x + u) - f x) / (2 * u) - zygG f x u)| ≤
      (3 * C / 4) / (u * (Real.log (1 / u)) ^ α) := by
  have hF : HasDerivAt (fun v => ∫ t in (0 : ℝ)..v, (f (x + t) - f x)) (f (x + u) - f x) u := by
    have hc : Continuous (fun t => f (x + t) - f x) :=
      (hf.comp (continuous_const.add continuous_id)).sub continuous_const
    exact (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hdiv : HasDerivAt (zygG f x)
      (((f (x + u) - f x) * u ^ 2 - (∫ t in (0 : ℝ)..u, (f (x + t) - f x)) * (2 * u)) / (u ^ 2) ^ 2) u :=
    hF.div hsq (pow_ne_zero 2 hu0.ne')
  have hder_eq : ((f (x + u) - f x) * u ^ 2 - (∫ t in (0 : ℝ)..u, (f (x + t) - f x)) * (2 * u)) / (u ^ 2) ^ 2 =
      (2 / u) * ((f (x + u) - f x) / (2 * u) - zygG f x u) := by
    simp only [zygG]
    field_simp [hu0.ne']
  rw [hder_eq] at hdiv
  refine ⟨hdiv, ?_⟩
  have h_id : ((f (x + u) - f x) / (2 * u) - zygG f x u) * u ^ 2 =
      ∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s)) := by
    have hsplit : (∫ t in (0 : ℝ)..u, f (x + t)) =
        (∫ t in (0 : ℝ)..(u / 2), f (x + t)) + (∫ t in (u / 2)..u, f (x + t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 (u / 2))
        ((hf.comp (continuous_const.add continuous_id)).intervalIntegrable (u / 2) u)).symm
    have hsub1 : (∫ t in (0 : ℝ)..(u / 2), f (x + t)) =
        ∫ s in (0 : ℝ)..(u / 2), f (x + u / 2 - s) := by
      have h := intervalIntegral.integral_comp_sub_left (fun t => f (x + t)) (u / 2) (a := 0) (b := u / 2)
      simp only [sub_zero, sub_self] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring_nf
    have hsub2 : (∫ t in (u / 2)..u, f (x + t)) =
        ∫ s in (0 : ℝ)..(u / 2), f (x + u / 2 + s) := by
      have h := intervalIntegral.integral_comp_add_right (fun t => f (x + t)) (u / 2) (a := 0) (b := u / 2)
      simp only [zero_add, add_halves] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring_nf
    have hint_fx : (∫ t in (0 : ℝ)..u, (f (x + t) - f x)) =
        (∫ t in (0 : ℝ)..u, f (x + t)) - u * f x := by
      have hi1 : IntervalIntegrable (fun t => f (x + t)) volume 0 u :=
        (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 u
      rw [intervalIntegral.integral_sub hi1 (continuous_const.intervalIntegrable 0 u)]
      simp
    have hconst : (∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x)) = (u / 2) * (f (x + u) + f x) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hiA : IntervalIntegrable (fun s => f (x + u) + f x) volume 0 (u / 2) :=
      continuous_const.intervalIntegrable 0 (u / 2)
    have hiB : IntervalIntegrable (fun s => f (x + u / 2 + s)) volume 0 (u / 2) :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 (u / 2)
    have hiC : IntervalIntegrable (fun s => f (x + u / 2 - s)) volume 0 (u / 2) :=
      (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (u / 2)
    have hRHS_eq : (∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s))) =
        (u / 2) * (f (x + u) + f x) - (∫ s in (0 : ℝ)..(u / 2), f (x + u / 2 + s)) -
          (∫ s in (0 : ℝ)..(u / 2), f (x + u / 2 - s)) := by
      rw [intervalIntegral.integral_sub (hiA.sub hiB) hiC, intervalIntegral.integral_sub hiA hiB, hconst]
    have h_int_eq : (∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s))) =
        (u / 2) * (f (x + u) + f x) - ∫ t in (0 : ℝ)..u, f (x + t) := by
      linarith [hRHS_eq, hsub1, hsub2, hsplit]
    rw [h_int_eq]
    simp only [zygG, hint_fx]
    field_simp [hu0.ne']
    ring
  have h_int_bound : |∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s))| ≤
      ∫ s in (0 : ℝ)..(u / 2), C * ((u / 2 + s) / (Real.log (1 / u)) ^ α) := by
    have hu2_pos : 0 < u / 2 := half_pos hu0
    calc |∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s))|
        ≤ ∫ s in (0 : ℝ)..(u / 2), |f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s)| :=
          intervalIntegral.abs_integral_le_integral_abs hu2_pos.le
      _ ≤ ∫ s in (0 : ℝ)..(u / 2), C * ((u / 2 + s) / (Real.log (1 / u)) ^ α) := by
          refine intervalIntegral.integral_mono_on hu2_pos.le ?_ ?_ fun s hs => ?_
          · exact (continuous_abs.comp (by fun_prop)).intervalIntegrable 0 (u / 2)
          · exact (continuous_const.mul ((continuous_const.add continuous_id).div_const _)).intervalIntegrable 0 (u / 2)
          · have hsplit_abs : f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s) =
                (f ((x + u / 2) + u / 2) + f ((x + u / 2) - u / 2) - 2 * f (x + u / 2)) -
                (f ((x + u / 2) + s) + f ((x + u / 2) - s) - 2 * f (x + u / 2)) := by
              ring_nf
            rw [hsplit_abs]
            have htri := abs_sub (f ((x + u / 2) + u / 2) + f ((x + u / 2) - u / 2) - 2 * f (x + u / 2))
              (f ((x + u / 2) + s) + f ((x + u / 2) - s) - 2 * f (x + u / 2))
            have hz1 := hzyg (x + u / 2) (u / 2) (by rw [abs_of_pos hu2_pos]; linarith)
            rw [abs_of_pos hu2_pos] at hz1
            have hlog_pos : 0 < (Real.log (1 / u)) ^ α :=
              Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hu0).mpr hu1)) α
            have hz1' : |f ((x + u / 2) + u / 2) + f ((x + u / 2) - u / 2) - 2 * f (x + u / 2)| ≤
                C * ((u / 2) / (Real.log (1 / u)) ^ α) :=
              hz1.trans (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hu2_pos.le hlog_pos (log_inv_mono hα hu2_pos (by linarith) hu1)) hC)
            have hz2' : |f ((x + u / 2) + s) + f ((x + u / 2) - s) - 2 * f (x + u / 2)| ≤
                C * (s / (Real.log (1 / u)) ^ α) := by
              rcases eq_or_lt_of_le hs.1 with rfl | hs0
              · simp only [add_zero, sub_zero, zero_div, mul_zero]
                rw [show f (x + u / 2) + f (x + u / 2) - 2 * f (x + u / 2) = 0 by ring, abs_zero]
              · have hz2 := hzyg (x + u / 2) s (by rw [abs_of_pos hs0]; linarith [hs.2])
                rw [abs_of_pos hs0] at hz2
                exact hz2.trans (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left hs0.le hlog_pos
                    (log_inv_mono hα hs0 (hs.2.trans (by linarith)) hu1)) hC)
            calc |f ((x + u / 2) + u / 2) + f ((x + u / 2) - u / 2) - 2 * f (x + u / 2) -
                    (f ((x + u / 2) + s) + f ((x + u / 2) - s) - 2 * f (x + u / 2))|
                ≤ |f ((x + u / 2) + u / 2) + f ((x + u / 2) - u / 2) - 2 * f (x + u / 2)| +
                    |f ((x + u / 2) + s) + f ((x + u / 2) - s) - 2 * f (x + u / 2)| := htri
              _ ≤ C * ((u / 2) / (Real.log (1 / u)) ^ α) + C * (s / (Real.log (1 / u)) ^ α) :=
                  add_le_add hz1' hz2'
              _ = C * ((u / 2 + s) / (Real.log (1 / u)) ^ α) := by ring
  have hint_rhs : (∫ s in (0 : ℝ)..(u / 2), C * ((u / 2 + s) / (Real.log (1 / u)) ^ α)) =
      (3 * C * u ^ 2 / 8) / (Real.log (1 / u)) ^ α := by
    have h1 : (fun s : ℝ => C * ((u / 2 + s) / (Real.log (1 / u)) ^ α)) =
        fun s => (C / (Real.log (1 / u)) ^ α) * (u / 2 + s) := by
      ext s; ring
    have hi_id : IntervalIntegrable (fun s : ℝ => s) volume 0 (u / 2) :=
      continuous_id.intervalIntegrable 0 (u / 2)
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 (u / 2)) hi_id]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_id]
    ring
  rw [hint_rhs] at h_int_bound
  have h_mid : |(f (x + u) - f x) / (2 * u) - zygG f x u| ≤ (3 * C / 8) / (Real.log (1 / u)) ^ α := by
    have h_abs_eq : |(f (x + u) - f x) / (2 * u) - zygG f x u| =
        |((f (x + u) - f x) / (2 * u) - zygG f x u) * u ^ 2| / u ^ 2 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hu0), mul_div_cancel_right₀ _ (sq_pos_of_pos hu0).ne']
    rw [h_abs_eq, h_id]
    calc |∫ s in (0 : ℝ)..(u / 2), (f (x + u) + f x - f (x + u / 2 + s) - f (x + u / 2 - s))| / u ^ 2
        ≤ ((3 * C * u ^ 2 / 8) / (Real.log (1 / u)) ^ α) / u ^ 2 :=
          div_le_div_of_nonneg_right h_int_bound (sq_nonneg u)
      _ = (3 * C / 8) / (Real.log (1 / u)) ^ α := by
          field_simp [hu0.ne']
  rw [abs_mul, abs_of_pos (div_pos two_pos hu0)]
  calc (2 / u) * |(f (x + u) - f x) / (2 * u) - zygG f x u|
      ≤ (2 / u) * ((3 * C / 8) / (Real.log (1 / u)) ^ α) :=
        mul_le_mul_of_nonneg_left h_mid (div_pos two_pos hu0).le
    _ = (3 * C / 4) / (u * (Real.log (1 / u)) ^ α) := by ring

private noncomputable def zygPhi (α u : ℝ) : ℝ :=
  1 / (u * (Real.log (1 / u)) ^ α)

private lemma zygPhi_nonneg {α u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ zygPhi α u := by
  have hlog : 0 < Real.log (1 / u) := Real.log_pos ((one_lt_div hu0).mpr hu1)
  exact div_nonneg zero_le_one (mul_nonneg hu0.le (Real.rpow_nonneg hlog.le α))

private lemma zygG_diff_bound {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hzyg : ∀ x δ : ℝ, |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ C * (|δ| / (Real.log (1 / |δ|)) ^ α))
    (x : ℝ) {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (hu₀₁ : u₀ ≤ u₁) (hu₁ : u₁ < 1) :
    |zygG f x u₁ - zygG f x u₀| ≤
      (3 * C / 4) * ∫ u in u₀..u₁, zygPhi α u := by
  let g' : ℝ → ℝ := fun u => (2 / u) * ((f (x + u) - f x) / (2 * u) - zygG f x u)
  have hderiv : ∀ u ∈ uIcc u₀ u₁, HasDerivAt (zygG f x) (g' u) u := by
    intro u hu
    rw [uIcc_of_le hu₀₁] at hu
    exact (zygG_deriv_bound hα hC hf hzyg x (hu₀.trans_le hu.1) (hu.2.trans_lt hu₁)).1
  have hcont_g' : ContinuousOn g' (uIcc u₀ u₁) := by
    rw [uIcc_of_le hu₀₁]
    intro u hu
    have hu_pos : u ≠ 0 := (hu₀.trans_le hu.1).ne'
    have hF_cont : ContinuousAt (fun v => ∫ t in (0 : ℝ)..v, (f (x + t) - f x)) u :=
      ((hf.comp (continuous_const.add continuous_id)).sub continuous_const).integral_hasStrictDerivAt 0 u |>.hasDerivAt.continuousAt
    have hG_cont : ContinuousAt (zygG f x) u := hF_cont.div ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hu_pos)
    have h1 : ContinuousAt (fun v => (2 / v) * ((f (x + v) - f x) / (2 * v) - zygG f x v)) u :=
      (continuousAt_const.div continuousAt_id hu_pos).mul
        ((((hf.continuousAt.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const).div
          (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero hu_pos)).sub hG_cont)
    exact h1.continuousWithinAt
  have hint_g' : IntervalIntegrable g' volume u₀ u₁ := hcont_g'.intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g']
  calc |∫ u in u₀..u₁, g' u|
      ≤ ∫ u in u₀..u₁, |g' u| := intervalIntegral.abs_integral_le_integral_abs hu₀₁
    _ ≤ ∫ u in u₀..u₁, (3 * C / 4) * zygPhi α u := by
        refine intervalIntegral.integral_mono_on hu₀₁ ?_ ?_ fun u hu => ?_
        · exact (continuous_abs.comp_continuousOn hcont_g').intervalIntegrable
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hu₀₁]
          intro u hu
          have hu_pos : 0 < u := hu₀.trans_le hu.1
          have hu_lt : u < 1 := hu.2.trans_lt hu₁
          have hlog_pos : 0 < Real.log (1 / u) := Real.log_pos ((one_lt_div hu_pos).mpr hu_lt)
          refine (ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const
            (continuousAt_id.mul ((continuousAt_const.div continuousAt_id hu_pos.ne').log (one_div_ne_zero hu_pos.ne') |>.rpow_const (Or.inl hlog_pos.ne')))
            (mul_ne_zero hu_pos.ne' (Real.rpow_pos_of_pos hlog_pos α).ne'))).continuousWithinAt
        · have hb := (zygG_deriv_bound hα hC hf hzyg x (hu₀.trans_le hu.1) (hu.2.trans_lt hu₁)).2
          linarith [show (3 * C / 4) / (u * (Real.log (1 / u)) ^ α) = (3 * C / 4) * zygPhi α u by simp [zygPhi]; ring]
    _ = (3 * C / 4) * ∫ u in u₀..u₁, zygPhi α u :=
        intervalIntegral.integral_const_mul _ _

private lemma phi_double_integral {α L : ℝ} (hα : 0 < α) (hL0 : 0 < L) (hL1 : L < 1) :
    IntegrableOn (fun t => ∫ u in t..L, zygPhi α u) (Ioc 0 (L / 2)) volume ∧
    (∫ t in Ioc 0 (L / 2), (∫ u in t..L, zygPhi α u)) ≤ L / (Real.log (1 / L)) ^ α := by
  let μ₁ : Measure ℝ := volume.restrict (Ioc 0 (L / 2))
  let μ₂ : Measure ℝ := volume.restrict (Ioc 0 L)
  let K : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then zygPhi α p.2 else 0
  have hK_meas : Measurable K := by
    have hphi_meas : Measurable (zygPhi α) := by
      unfold zygPhi
      fun_prop
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (hphi_meas.comp measurable_snd) measurable_const
  have hK_lint : (∫⁻ p, ENNReal.ofReal (K p) ∂(μ₁.prod μ₂)) ≤
      ENNReal.ofReal (L / (Real.log (1 / L)) ^ α) := by
    rw [lintegral_prod_symm _ (hK_meas.ennreal_ofReal).aemeasurable]
    have h_inner : ∀ u ∈ Ioc 0 L,
        (∫⁻ t, ENNReal.ofReal (K (t, u)) ∂μ₁) ≤ ENNReal.ofReal (1 / (Real.log (1 / L)) ^ α) := by
      intro u hu
      have hu1 : u < 1 := hu.2.trans_lt hL1
      have hphi_nn : 0 ≤ zygPhi α u := zygPhi_nonneg hu.1 hu1
      have h_eq : (∫⁻ t, ENNReal.ofReal (K (t, u)) ∂μ₁) =
          ∫⁻ t in Ioc 0 (min u (L / 2)), ENNReal.ofReal (zygPhi α u) ∂volume := by
        have h_ind : (fun t => ENNReal.ofReal (K (t, u))) =
            (Iic u).indicator (fun _ => ENNReal.ofReal (zygPhi α u)) := by
          ext t
          by_cases htu : t ≤ u
          · simp [K, htu, Set.indicator]
          · simp [K, htu, Set.indicator]
        rw [h_ind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          show Iic u ∩ Ioc 0 (L / 2) = Ioc 0 (min u (L / 2)) by
            ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto]
      rw [h_eq, setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul hphi_nn, mul_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_min : min u (L / 2) ≤ u := min_le_left _ _
      calc min u (L / 2) * zygPhi α u
          ≤ u * zygPhi α u := mul_le_mul_of_nonneg_right h_min hphi_nn
        _ = 1 / (Real.log (1 / u)) ^ α := by
            simp only [zygPhi]
            field_simp [hu.1.ne']
        _ ≤ 1 / (Real.log (1 / L)) ^ α := by
            have hlogL : 0 < (Real.log (1 / L)) ^ α :=
              Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hL0).mpr hL1)) α
            exact div_le_div_of_nonneg_left zero_le_one hlogL (log_inv_mono hα hu.1 hu.2 hL1)
    calc (∫⁻ u, ∫⁻ t, ENNReal.ofReal (K (t, u)) ∂μ₁ ∂μ₂)
        ≤ ∫⁻ _u, ENNReal.ofReal (1 / (Real.log (1 / L)) ^ α) ∂μ₂ :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc h_inner)
      _ = ENNReal.ofReal (1 / (Real.log (1 / L)) ^ α) * volume (Ioc 0 L) := by
          simp [μ₂]
      _ = ENNReal.ofReal (L / (Real.log (1 / L)) ^ α) := by
          have hlogL_nn : 0 ≤ (Real.log (1 / L)) ^ α :=
            (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hL0).mpr hL1)) α).le
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hlogL_nn)]
          congr 1; ring
  have hK_int : Integrable K (μ₁.prod μ₂) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    have hK_ae_nn : ∀ᵐ p ∂(μ₁.prod μ₂), 0 ≤ K p := by
      have h_mem : ∀ᵐ p ∂(μ₁.prod μ₂), p ∈ (Ioc 0 (L / 2)) ×ˢ (Ioc 0 L) := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [h_mem] with p hp
      by_cases hp12 : p.1 ≤ p.2
      · simp only [K, hp12, ↓reduceIte]
        exact zygPhi_nonneg hp.2.1 (hp.2.2.trans_lt hL1)
      · simp [K, hp12]
    have h_enorm : (∫⁻ p, ‖K p‖ₑ ∂(μ₁.prod μ₂)) = ∫⁻ p, ENNReal.ofReal (K p) ∂(μ₁.prod μ₂) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hK_ae_nn] with p hp
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hp]
    unfold HasFiniteIntegral
    rw [h_enorm]
    exact hK_lint.trans_lt ENNReal.ofReal_lt_top
  have h_eq_fun : ∀ t ∈ Ioc 0 (L / 2), (∫ u in t..L, zygPhi α u) = ∫ u, K (t, u) ∂μ₂ := by
    intro t ht
    have h_ind : (fun u => K (t, u)) = (Ici t).indicator (zygPhi α) := by
      ext u; simp [K, Set.indicator]
    rw [intervalIntegral.integral_of_le (ht.2.trans (half_le_self hL0.le)),
      h_ind, setIntegral_indicator measurableSet_Ici,
      show Ioc 0 L ∩ Ici t = Icc t L by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans_le h.1, h.2⟩, h.1⟩⟩,
      ← setIntegral_congr_set Ioc_ae_eq_Icc]
  refine ⟨?_, ?_⟩
  · exact hK_int.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => (h_eq_fun t ht).symm))
  · rw [setIntegral_congr_fun measurableSet_Ioc h_eq_fun]
    have hK_nn_int : ∀ᵐ p ∂(μ₁.prod μ₂), 0 ≤ K p := by
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      by_cases hp12 : p.1 ≤ p.2
      · simp [K, hp12, zygPhi_nonneg hp.2.1 (hp.2.2.trans_lt hL1)]
      · simp [K, hp12]
    have h_int_eq : (∫ t, ∫ u, K (t, u) ∂μ₂ ∂μ₁) = (∫⁻ p, ENNReal.ofReal (K p) ∂(μ₁.prod μ₂)).toReal := by
      rw [← integral_prod K hK_int, integral_eq_lintegral_of_nonneg_ae hK_nn_int hK_meas.aestronglyMeasurable]
    rw [h_int_eq]
    have hlogL_nn : 0 ≤ (Real.log (1 / L)) ^ α :=
      (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hL0).mpr hL1)) α).le
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hL0.le hlogL_nn) hK_lint

private lemma half_interval_bound {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {f f' : ℝ → ℝ}
    (hf : Continuous f)
    (hzyg : ∀ x δ : ℝ, |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ C * (|δ| / (Real.log (1 / |δ|)) ^ α))
    (hf' : ∀ u v : ℝ, IntervalIntegrable f' volume u v ∧ (∫ y in u..v, f' y) = f v - f u)
    {a c : ℝ} (hac : a < c) (hca : c - a < 1) :
    IntervalIntegrable (fun x =>
      |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
        (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) volume a ((a + c) / 2) ∧
    (∫ x in a..((a + c) / 2),
      |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
        (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) ≤
      C * ((c - a) / (Real.log (1 / (c - a))) ^ α) := by
  set L := c - a
  have hL0 : 0 < L := sub_pos.mpr hac
  have hL1 : L < 1 := hca
  have hm : a ≤ (a + c) / 2 := by linarith
  let G : ℝ → ℝ := fun x =>
    |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
      (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|
  let B : ℝ → ℝ := fun x =>
    (C / 2) / (Real.log (1 / L)) ^ α + (3 * C / 4) * ∫ u in (x - a)..L, zygPhi α u
  have h_ptwise : ∀ x ∈ Ioo a ((a + c) / 2), G x ≤ B x := by
    intro x hx
    have hax : a < x := hx.1
    have hxc : x < c := hx.2.trans (by linarith)
    have h_eq1 : (∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) = zygH f x (x - a) := by
      rw [intervalIntegral.integral_div, ibp_left hf' hax.le, zygH]
    have h_eq2 : (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2) = zygG f x (c - x) := by
      rw [intervalIntegral.integral_div, ibp_right hf' hxc.le, zygG]
    have hx_a_pos : 0 < x - a := sub_pos.mpr hax
    have hc_x_pos : 0 < c - x := sub_pos.mpr hxc
    have hx_a_le : x - a ≤ c - x := by linarith [hx.2]
    have hc_x_le : c - x ≤ L := by linarith
    have hx_a_lt1 : x - a < 1 := hx_a_le.trans_lt (hc_x_le.trans_lt hL1)
    have hc_x_lt1 : c - x < 1 := hc_x_le.trans_lt hL1
    have h1 := zygH_sub_zygG_bound hα hC hf hzyg x hx_a_pos hx_a_lt1
    have h2 := zygG_diff_bound hα hC hf hzyg x hx_a_pos hx_a_le hc_x_lt1
    have hlog_le : (C / 2) / (Real.log (1 / (x - a))) ^ α ≤ (C / 2) / (Real.log (1 / L)) ^ α := by
      have hlogL : 0 < (Real.log (1 / L)) ^ α :=
        Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hL0).mpr hL1)) α
      exact div_le_div_of_nonneg_left (by positivity) hlogL (log_inv_mono hα hx_a_pos (by linarith [hx.2]) hL1)
    have h_int_le : (∫ u in (x - a)..(c - x), zygPhi α u) ≤ ∫ u in (x - a)..L, zygPhi α u := by
      have h_cont : ContinuousOn (zygPhi α) (uIcc (x - a) L) := by
        rw [uIcc_of_le (by linarith)]
        intro u hu
        have hu0 : 0 < u := hx_a_pos.trans_le hu.1
        have hu1 : u < 1 := hu.2.trans_lt hL1
        have hlog : 0 < Real.log (1 / u) := Real.log_pos ((one_lt_div hu0).mpr hu1)
        exact (ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((continuousAt_const.div continuousAt_id hu0.ne').log (one_div_ne_zero hu0.ne') |>.rpow_const (Or.inl hlog.ne')))
          (mul_ne_zero hu0.ne' (Real.rpow_pos_of_pos hlog α).ne')).continuousWithinAt
      have hint_all : IntervalIntegrable (zygPhi α) volume (x - a) L := h_cont.intervalIntegrable
      have hmem : c - x ∈ uIcc (x - a) L := mem_uIcc.mpr (Or.inl ⟨hx_a_le, hc_x_le⟩)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem))
        (hint_all.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc))
      rw [← hsplit]
      refine le_add_of_nonneg_right ?_
      refine intervalIntegral.integral_nonneg hc_x_le fun u hu => ?_
      exact zygPhi_nonneg (hx_a_pos.trans_le (hx_a_le.trans hu.1)) (hu.2.trans_lt hL1)
    calc G x = |zygH f x (x - a) - zygG f x (c - x)| := by simp only [G, h_eq1, h_eq2]
      _ ≤ |zygH f x (x - a) - zygG f x (x - a)| + |zygG f x (x - a) - zygG f x (c - x)| :=
          abs_sub_le _ _ _
      _ = |zygH f x (x - a) - zygG f x (x - a)| + |zygG f x (c - x) - zygG f x (x - a)| := by
          rw [abs_sub_comm (zygG f x (x - a))]
      _ ≤ (C / 2) / (Real.log (1 / (x - a))) ^ α + (3 * C / 4) * ∫ u in (x - a)..(c - x), zygPhi α u :=
          add_le_add h1 h2
      _ ≤ B x := add_le_add hlog_le (mul_le_mul_of_nonneg_left h_int_le (by positivity))
  have ⟨hphi_int, hphi_bound⟩ := phi_double_integral hα hL0 hL1
  have hB2_int : IntervalIntegrable (fun x => (3 * C / 4) * ∫ u in (x - a)..L, zygPhi α u) volume a ((a + c) / 2) := by
    have hphi_ii : IntervalIntegrable (fun t => ∫ u in t..L, zygPhi α u) volume 0 (L / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hL0).le).mpr hphi_int
    have h_comp := (hphi_ii.comp_sub_right a).const_mul (3 * C / 4)
    simpa only [zero_add, show L / 2 + a = (a + c) / 2 by ring] using h_comp
  have hB_int : IntervalIntegrable B volume a ((a + c) / 2) :=
    (continuous_const.intervalIntegrable a ((a + c) / 2)).add hB2_int
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioc a ((a + c) / 2))) := by
    have h_eq_ae : ∀ᵐ x ∂(volume.restrict (Ioc a ((a + c) / 2))),
        G x = |zygH f x (x - a) - zygG f x (c - x)| := by
      have h_mem : ∀ᵐ x ∂(volume.restrict (Ioc a ((a + c) / 2))), x ∈ Ioo a ((a + c) / 2) := by
        have h_ae : Ioo a ((a + c) / 2) =ᵐ[volume] Ioc a ((a + c) / 2) := Ioo_ae_eq_Ioc
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [h_ae.symm.mem_iff] with x hx hmem
        exact hx.mp hmem
      filter_upwards [h_mem] with x hx
      have hax : a ≤ x := hx.1.le
      have hxc : x ≤ c := by linarith [hx.2]
      simp only [G]
      rw [intervalIntegral.integral_div, ibp_left hf' hax,
        intervalIntegral.integral_div, ibp_right hf' hxc]
      rfl
    have h_cont_on : ContinuousOn (fun x => |zygH f x (x - a) - zygG f x (c - x)|) (Ioo a ((a + c) / 2)) := by
      intro x hx
      have h_sub1 : ContinuousAt (fun z => ∫ t in (0 : ℝ)..(z - a), (f z - f (z - t))) x := by
        have h_eq : (fun z => ∫ t in (0 : ℝ)..(z - a), (f z - f (z - t))) =
            fun z => (z - a) * f z - ∫ y in a..z, f y := by
          ext z
          have h_comp := intervalIntegral.integral_comp_sub_left f z (a := 0) (b := z - a)
          simp only [sub_zero, sub_sub_cancel] at h_comp
          have hi2 : IntervalIntegrable (fun t => f (z - t)) volume 0 (z - a) :=
            (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (z - a)
          rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 (z - a)) hi2,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, h_comp]
        rw [h_eq]
        exact ((continuousAt_id.sub continuousAt_const).mul hf.continuousAt).sub
          ((hf.integral_hasStrictDerivAt a x).hasDerivAt.continuousAt)
      have h_sub2 : ContinuousAt (fun z => ∫ t in (0 : ℝ)..(c - z), (f (z + t) - f z)) x := by
        have h_eq : (fun z => ∫ t in (0 : ℝ)..(c - z), (f (z + t) - f z)) =
            fun z => (∫ y in z..c, f y) - (c - z) * f z := by
          ext z
          have h_comp := intervalIntegral.integral_comp_add_left f z (a := 0) (b := c - z)
          simp only [add_zero, add_sub_cancel] at h_comp
          have hi1 : IntervalIntegrable (fun t => f (z + t)) volume 0 (c - z) :=
            (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 (c - z)
          rw [intervalIntegral.integral_sub hi1 (continuous_const.intervalIntegrable 0 (c - z)),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, h_comp]
        rw [h_eq]
        have h_int_z : ContinuousAt (fun z => ∫ y in z..c, f y) x := by
          have h_symm : (fun z => ∫ y in z..c, f y) = fun z => -∫ y in c..z, f y := by
            ext z; exact intervalIntegral.integral_symm c z
          rw [h_symm]
          exact (hf.integral_hasStrictDerivAt c x).hasDerivAt.continuousAt.neg
        exact h_int_z.sub ((continuousAt_const.sub continuousAt_id).mul hf.continuousAt)
      have hH_cont : ContinuousAt (fun z => zygH f z (z - a)) x :=
        h_sub1.div ((continuousAt_id.sub continuousAt_const).pow 2) (pow_ne_zero 2 (sub_pos.mpr hx.1).ne')
      have hG_cont : ContinuousAt (fun z => zygG f z (c - z)) x :=
        h_sub2.div ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 (sub_pos.mpr (by linarith [hx.2])).ne')
      exact (continuous_abs.continuousAt.comp (hH_cont.sub hG_cont)).continuousWithinAt
    have h_meas_rhs : AEStronglyMeasurable (fun x => |zygH f x (x - a) - zygG f x (c - x)|)
        (volume.restrict (Ioc a ((a + c) / 2))) := by
      have h_restrict : volume.restrict (Ioc a ((a + c) / 2)) = volume.restrict (Ioo a ((a + c) / 2)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [h_restrict]
      exact h_cont_on.aestronglyMeasurable measurableSet_Ioo
    exact h_meas_rhs.congr (h_eq_ae.mono fun _ hx => hx.symm)
  have hG_int : IntervalIntegrable G volume a ((a + c) / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm]
    refine Integrable.mono' hB_int.1 hG_meas ?_
    have h_mem : ∀ᵐ x ∂(volume.restrict (Ioc a ((a + c) / 2))), x ∈ Ioo a ((a + c) / 2) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(Ioo_ae_eq_Ioc (a := a) (b := (a + c) / 2)).symm.mem_iff] with x hx hmem
      exact hx.mp hmem
    filter_upwards [h_mem] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact h_ptwise x hx
  refine ⟨hG_int, ?_⟩
  calc (∫ x in a..((a + c) / 2), G x)
      ≤ ∫ x in a..((a + c) / 2), B x :=
        intervalIntegral.integral_mono_on_of_le_Ioo hm hG_int hB_int h_ptwise
    _ = ((a + c) / 2 - a) * ((C / 2) / (Real.log (1 / L)) ^ α) +
          (3 * C / 4) * ∫ x in a..((a + c) / 2), ∫ u in (x - a)..L, zygPhi α u := by
        rw [show B = fun x => (C / 2) / (Real.log (1 / L)) ^ α + (3 * C / 4) * ∫ u in (x - a)..L, zygPhi α u from rfl,
          intervalIntegral.integral_add (continuous_const.intervalIntegrable a ((a + c) / 2)) hB2_int,
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    _ = (L / 2) * ((C / 2) / (Real.log (1 / L)) ^ α) +
          (3 * C / 4) * ∫ t in Ioc 0 (L / 2), ∫ u in t..L, zygPhi α u := by
        congr 1
        · ring
        · congr 1
          have h := intervalIntegral.integral_comp_sub_right
            (fun t => ∫ u in t..L, zygPhi α u) a (a := a) (b := (a + c) / 2)
          simp only [sub_self, show (a + c) / 2 - a = L / 2 by ring] at h
          rw [h, intervalIntegral.integral_of_le (half_pos hL0).le]
    _ ≤ (L / 2) * ((C / 2) / (Real.log (1 / L)) ^ α) +
          (3 * C / 4) * (L / (Real.log (1 / L)) ^ α) := by
        gcongr
    _ = C * (L / (Real.log (1 / L)) ^ α) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro α f f' hα hf ⟨C, hzyg⟩ hf'
  have hα_pos : 0 < α := lt_trans (by norm_num) hα
  have hC_nonneg : 0 ≤ C := by
    have h12 : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hz := hzyg 0 (1 / 2) h12
    have hpos : 0 < |(1 / 2 : ℝ)| / (Real.log (1 / |(1 / 2 : ℝ)|)) ^ α := by
      rw [abs_of_pos (by norm_num)]
      exact div_pos (by norm_num) (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) α)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hz) hpos
  refine ⟨2 * C, fun a c hac hca => ?_⟩
  have h_left := half_interval_bound hα_pos hC_nonneg hf hzyg hf' hac hca
  let g : ℝ → ℝ := fun y => f (a + c - y)
  let g' : ℝ → ℝ := fun y => -f' (a + c - y)
  have hg : Continuous g := hf.comp (continuous_const.sub continuous_id)
  have hg_zyg : ∀ x δ : ℝ, |δ| < 1 →
      |g (x + δ) + g (x - δ) - 2 * g x| ≤ C * (|δ| / (Real.log (1 / |δ|)) ^ α) := by
    intro x δ hδ
    have hz := hzyg (a + c - x) (-δ) (by simpa using hδ)
    simp only [g, abs_neg] at hz ⊢
    convert hz using 2
    ring_nf
  have hg' : ∀ u v : ℝ, IntervalIntegrable g' volume u v ∧ (∫ y in u..v, g' y) = g v - g u := by
    intro u v
    constructor
    · have h0 := (((hf' (a + c - v) (a + c - u)).1.comp_sub_left (a + c)).neg).symm
      simp only [sub_sub_cancel] at h0
      exact ⟨h0.1, h0.2⟩
    · simp only [g', g, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left f' (a + c), (hf' (a + c - v) (a + c - u)).2]
      ring
  have h_right_raw := half_interval_bound hα_pos hC_nonneg hg hg_zyg hg' hac hca
  have h_symm_eq : ∀ x : ℝ,
      |(∫ y in a..x, g' y * (y - a) / (x - a) ^ 2) -
        (∫ y in x..c, g' y * (c - y) / (c - x) ^ 2)| =
      |(∫ y in a..(a + c - x), f' y * (y - a) / (a + c - x - a) ^ 2) -
        (∫ y in (a + c - x)..c, f' y * (c - y) / (c - (a + c - x)) ^ 2)| := by
    intro x
    have h1 : (∫ y in a..x, g' y * (y - a) / (x - a) ^ 2) =
        -(∫ y in (a + c - x)..c, f' y * (c - y) / (c - (a + c - x)) ^ 2) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun y => f' y * (c - y) / (c - (a + c - x)) ^ 2) (a + c) (a := a) (b := x)
      simp only [show a + c - a = c by ring] at hsub
      rw [← hsub, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [g']
      have heq2 : c - (a + c - x) = x - a := by ring
      have heq3 : c - (a + c - y) = y - a := by ring
      rw [heq2, heq3]
      ring
    have h2 : (∫ y in x..c, g' y * (c - y) / (c - x) ^ 2) =
        -(∫ y in a..(a + c - x), f' y * (y - a) / (a + c - x - a) ^ 2) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun y => f' y * (y - a) / (a + c - x - a) ^ 2) (a + c) (a := x) (b := c)
      simp only [show a + c - c = a by ring] at hsub
      rw [← hsub, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [g']
      have heq1 : a + c - x - a = c - x := by ring
      have heq3 : a + c - y - a = c - y := by ring
      rw [heq1, heq3]
      ring
    rw [h1, h2, neg_sub_neg, abs_sub_comm]
  have h_right_int : IntervalIntegrable (fun x =>
      |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
        (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) volume ((a + c) / 2) c := by
    have h_comp := h_right_raw.1.comp_sub_left (a + c)
    simp only [show a + c - a = c by ring, show a + c - (a + c) / 2 = (a + c) / 2 by ring] at h_comp
    have h_eq_fn : ∀ x,
        |(∫ y in a..(a + c - x), g' y * (y - a) / (a + c - x - a) ^ 2) -
          (∫ y in (a + c - x)..c, g' y * (c - y) / (c - (a + c - x)) ^ 2)| =
        |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
          (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)| := by
      intro x
      rw [h_symm_eq (a + c - x)]
      simp only [sub_sub_cancel]
    exact ⟨h_comp.symm.1.congr_fun (fun x _ => h_eq_fn x) measurableSet_Ioc,
      h_comp.symm.2.congr_fun (fun x _ => h_eq_fn x) measurableSet_Ioc⟩
  have h_right_val : (∫ x in ((a + c) / 2)..c,
      |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
        (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) ≤
      C * ((c - a) / (Real.log (1 / (c - a))) ^ α) := by
    have h_eq : (∫ x in ((a + c) / 2)..c,
        |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
          (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) =
        ∫ x in a..((a + c) / 2),
          |(∫ y in a..x, g' y * (y - a) / (x - a) ^ 2) -
            (∫ y in x..c, g' y * (c - y) / (c - x) ^ 2)| := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x => |(∫ y in a..x, f' y * (y - a) / (x - a) ^ 2) -
          (∫ y in x..c, f' y * (c - y) / (c - x) ^ 2)|) (a + c) (a := a) (b := (a + c) / 2)
      simp only [show a + c - a = c by ring, show a + c - (a + c) / 2 = (a + c) / 2 by ring] at hsub
      rw [← hsub, intervalIntegral.integral_congr fun x _ => (h_symm_eq x).symm]
    rw [h_eq]
    exact h_right_raw.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h_left.1 h_right_int]
  calc (∫ x in a..((a + c) / 2), _) + (∫ x in ((a + c) / 2)..c, _)
      ≤ C * ((c - a) / (Real.log (1 / (c - a))) ^ α) +
          C * ((c - a) / (Real.log (1 / (c - a))) ^ α) := add_le_add h_left.2 h_right_val
    _ = 2 * C * ((c - a) / (Real.log (1 / (c - a))) ^ α) := by ring
