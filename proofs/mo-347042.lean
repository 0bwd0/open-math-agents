import OMAStatements.S_mo_347042
import Mathlib

namespace OMA.W256B

open MeasureTheory Filter Topology Metric

lemma young1 (p s t : ℝ) (hp : 1 < p) (hs : 0 < s) (ht : 0 ≤ t) :
    t ≤ s ^ (1 - p) * t ^ p + s := by
  rcases le_or_gt t s with h | h
  · have : 0 ≤ s ^ (1 - p) * t ^ p := by positivity
    linarith
  · have h1 : 1 ≤ t / s := by rw [le_div_iff₀ hs]; linarith
    have h2 : t / s ≤ (t / s) ^ p := Real.self_le_rpow_of_one_le h1 hp.le
    have h3 : (t / s) ^ p = t ^ p / s ^ p := Real.div_rpow ht hs.le p
    have h4 : s ^ (1 - p) = s / s ^ p := by
      rw [Real.rpow_sub hs, Real.rpow_one]
    have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs p
    have : t ≤ s ^ (1 - p) * t ^ p := by
      rw [h4]
      rw [h3, le_div_iff₀ hsp] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hsp]
      have h5 : t / s * s ^ p * s = t * s ^ p := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
    linarith

lemma scal (p a δ R : ℝ) (hpa : p + 2 * a - 2 ≤ 0) (hδ : 0 < δ) (hR : 1 ≤ R) :
    (δ / R) ^ (1 - p) * (5 * R ^ 2) ^ a / R ≤ δ ^ (1 - p) * 5 ^ a := by
  have hR0 : 0 < R := by linarith
  have e1 : (δ / R) ^ (1 - p) = δ ^ (1 - p) * R ^ (p - 1) := by
    rw [Real.div_rpow hδ.le hR0.le, div_eq_mul_inv, ← Real.rpow_neg hR0.le, neg_sub]
  have e2 : (5 * R ^ 2) ^ a = 5 ^ a * R ^ (2 * a) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hR0.le]
    norm_cast
  have e3 : R ^ (p - 1) * R ^ (2 * a) / R = R ^ (p + 2 * a - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    ring_nf
  have e4 : R ^ (p + 2 * a - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR hpa
  have : (δ / R) ^ (1 - p) * (5 * R ^ 2) ^ a / R =
      δ ^ (1 - p) * 5 ^ a * (R ^ (p - 1) * R ^ (2 * a) / R) := by
    rw [e1, e2]; ring
  rw [this, e3]
  have : 0 ≤ δ ^ (1 - p) * 5 ^ a := by positivity
  nlinarith

lemma pw (p a M δ R r t e : ℝ) (hp : 1 < p) (hpa : p + 2 * a - 2 ≤ 0) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hR : 1 ≤ R) (hr2 : r ≤ 2 * R) (hr0 : 0 ≤ r) (ht : 0 ≤ t)
    (he : e ≤ M / R) :
    t * e ≤ M * δ ^ (1 - p) * 5 ^ a * (t ^ p * (1 + r ^ 2) ^ (-a)) + M * δ / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  set s := δ / R with hs
  have hs0 : 0 < s := div_pos hδ hR0
  have hy := young1 p s t hp hs0 ht
  have hw : t ^ p ≤ (5 * R ^ 2) ^ a * (t ^ p * (1 + r ^ 2) ^ (-a)) := by
    have h1 : 0 < 1 + r ^ 2 := by positivity
    have h2 : (1 + r ^ 2) ^ a ≤ (5 * R ^ 2) ^ a :=
      Real.rpow_le_rpow h1.le (by nlinarith) ha
    have h3 : (1 + r ^ 2) ^ a * (1 + r ^ 2) ^ (-a) = 1 := by
      rw [← Real.rpow_add h1]; simp
    have h4 : 0 ≤ t ^ p * (1 + r ^ 2) ^ (-a) := by positivity
    calc t ^ p = (1 + r ^ 2) ^ a * (t ^ p * (1 + r ^ 2) ^ (-a)) := by
          rw [mul_left_comm, h3, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h4
  have hsc := scal p a δ R hpa hδ hR
  have hW0 : 0 ≤ t ^ p * (1 + r ^ 2) ^ (-a) := by positivity
  have hsp : 0 ≤ s ^ (1 - p) := by positivity
  calc t * e ≤ t * (M / R) := by
        rcases eq_or_lt_of_le ht with h | h
        · rw [← h]; simp
        · exact mul_le_mul_of_nonneg_left he ht
    _ ≤ (s ^ (1 - p) * t ^ p + s) * (M / R) :=
        mul_le_mul_of_nonneg_right hy (div_nonneg hM hR0.le)
    _ ≤ (s ^ (1 - p) * ((5 * R ^ 2) ^ a * (t ^ p * (1 + r ^ 2) ^ (-a))) + s) * (M / R) := by
        gcongr
    _ = M * ((δ / R) ^ (1 - p) * (5 * R ^ 2) ^ a / R) * (t ^ p * (1 + r ^ 2) ^ (-a))
          + M * δ / R ^ 2 := by
        rw [hs]; field_simp
    _ ≤ M * (δ ^ (1 - p) * 5 ^ a) * (t ^ p * (1 + r ^ 2) ^ (-a)) + M * δ / R ^ 2 := by
        gcongr
    _ = _ := by ring


noncomputable def gb : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def G0 (z : ℂ) : ℂ := ((gb z : ℝ) : ℂ)

lemma G0_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 :=
  Complex.ofRealCLM.contDiff.comp gb.contDiff

lemma G0_supp : HasCompactSupport G0 := gb.hasCompactSupport.comp_left Complex.ofReal_zero

lemma G0_one (z : ℂ) (hz : ‖z‖ ≤ 1) : G0 z = 1 := by
  have : gb z = 1 := gb.one_of_mem_closedBall (by simpa [gb] using hz)
  simp [G0, this]

lemma G0_zero (z : ℂ) (hz : 2 ≤ ‖z‖) : G0 z = 0 := by
  have : gb z = 0 := gb.zero_of_le_dist (by simpa [gb] using hz)
  simp [G0, this]

lemma fd_zero (y : ℂ) (hy : ‖y‖ < 1 ∨ 2 < ‖y‖) : fderiv ℝ G0 y = 0 := by
  rcases hy with hy | hy
  · have hev : G0 =ᶠ[𝓝 y] fun _ => (1 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact G0_one z (le_of_lt hz)
    rw [hev.fderiv_eq]; simp
  · have hev : G0 =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact G0_zero z (le_of_lt hz)
    rw [hev.fderiv_eq]; simp

lemma fd_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ y, ‖fderiv ℝ G0 y‖ ≤ M := by
  have hc : Continuous (fderiv ℝ G0) := G0_smooth.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support (G0_supp.fderiv (𝕜 := ℝ))
  exact ⟨max M 1, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩

lemma dbar_le (φ : ℂ → ℂ) (z : ℂ) : ‖OMA.S_mo_347042.dbar φ z‖ ≤ ‖fderiv ℝ φ z‖ := by
  unfold OMA.S_mo_347042.dbar
  rw [norm_div]
  have h1 := (fderiv ℝ φ z).le_opNorm 1
  have h2 := (fderiv ℝ φ z).le_opNorm Complex.I
  simp only [norm_one, mul_one, Complex.norm_I] at h1 h2
  have h3 := norm_add_le (fderiv ℝ φ z 1) (Complex.I * fderiv ℝ φ z Complex.I)
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ (by norm_num)]
  linarith

noncomputable def phi (R : ℝ) (z : ℂ) : ℂ := G0 (R⁻¹ • z)

lemma fd_phi (R : ℝ) (z : ℂ) : fderiv ℝ (phi R) z = R⁻¹ • fderiv ℝ G0 (R⁻¹ • z) := by
  have := fderiv_comp_smul (𝕜 := ℝ) (f := G0) (x := z) R⁻¹
  exact this

lemma phi_test (R : ℝ) (hR : 0 < R) : OMA.S_mo_347042.IsTestFunction Set.univ (phi R) := by
  refine ⟨?_, ?_, Set.subset_univ _⟩
  · exact G0_smooth.comp (contDiff_const_smul _)
  · exact G0_supp.comp_smul (inv_ne_zero hR.ne')

lemma norm_smul_inv (R : ℝ) (hR : 0 < R) (z : ℂ) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]

lemma dbar_phi (R : ℝ) (hR : 0 < R) (M : ℝ) (hM : ∀ y, ‖fderiv ℝ G0 y‖ ≤ M) (z : ℂ) :
    ‖OMA.S_mo_347042.dbar (phi R) z‖ ≤ M / R ∧
      (‖z‖ < R ∨ 2 * R < ‖z‖ → OMA.S_mo_347042.dbar (phi R) z = 0) := by
  constructor
  · refine (dbar_le _ z).trans ?_
    rw [fd_phi, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM _) hR.le
  · intro h
    have : fderiv ℝ (phi R) z = 0 := by
      rw [fd_phi, fd_zero]
      · simp
      rw [norm_smul_inv R hR]
      rcases h with h | h
      · left; rw [div_lt_one hR]; exact h
      · right; rw [lt_div_iff₀ hR]; exact h
    simp [OMA.S_mo_347042.dbar, this]


noncomputable def fI : ℂ → ℂ := Set.indicator (closedBall (0 : ℂ) 1) (fun _ => (1 : ℂ))

lemma fI_loc (p : ℝ) : OMA.S_mo_347042.LocLp p Set.univ fI := by
  intro K hK _
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine MemLp.of_bound ((measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable)
    1 (ae_of_all _ fun z => ?_)
  unfold fI
  exact (norm_indicator_le_norm_self _ _).trans (by simp)

lemma fI_fin (p b : ℝ) (hp : 0 < p) : OMA.S_mo_347042.wInt p b Set.univ fI < ⊤ := by
  unfold OMA.S_mo_347042.wInt
  rw [Measure.restrict_univ]
  calc ∫⁻ z, ENNReal.ofReal (‖fI z‖ ^ p * (1 + ‖z‖ ^ 2) ^ b)
      ≤ ∫⁻ z, (closedBall (0 : ℂ) 1).indicator (fun _ => ENNReal.ofReal (2 ^ |b|)) z := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ closedBall (0 : ℂ) 1
        · rw [Set.indicator_of_mem hz]
          apply ENNReal.ofReal_le_ofReal
          have hz' : ‖z‖ ≤ 1 := by simpa using hz
          have e1 : fI z = 1 := by simp [fI, Set.indicator_of_mem hz]
          rw [e1, norm_one, Real.one_rpow, one_mul]
          have h1 : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          have h2 : 1 + ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
          calc (1 + ‖z‖ ^ 2) ^ b ≤ (1 + ‖z‖ ^ 2) ^ |b| :=
                Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self b)
            _ ≤ 2 ^ |b| := Real.rpow_le_rpow (by linarith) h2 (abs_nonneg b)
        · have e1 : fI z = 0 := by simp [fI, Set.indicator_of_notMem hz]
          dsimp only
          rw [e1, norm_zero, Real.zero_rpow hp.ne', zero_mul, ENNReal.ofReal_zero]
          exact bot_le
    _ = ENNReal.ofReal (2 ^ |b|) * volume (closedBall (0 : ℂ) 1) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

lemma int_fI (R : ℝ) (hR : 1 ≤ R) :
    ∫ z, fI z * phi R z = ((volume (closedBall (0 : ℂ) 1)).toReal : ℂ) := by
  have hR0 : 0 < R := by linarith
  have : (fun z => fI z * phi R z) = fI := by
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · have hz' : ‖z‖ ≤ 1 := by simpa using hz
      have : phi R z = 1 := by
        apply G0_one
        rw [norm_smul_inv R hR0, div_le_one hR0]
        linarith
      rw [this, mul_one]
    · simp [fI, Set.indicator_of_notMem hz]
  rw [this]
  unfold fI
  rw [integral_indicator_const _ measurableSet_closedBall]
  simp [Measure.real]

theorem key (p a b : ℝ) (C : NNReal) (hp : 1 < p) (ha : 0 < a) (hpa : a ≤ 1 - p / 2) :
    ¬ OMA.S_mo_347042.HormanderLpEstimate p a b C := by
  intro hH
  obtain ⟨u, -, hweak, hbd⟩ := hH Set.univ isOpen_univ isConnected_univ fI (fI_loc p)
    (fI_fin p b (by linarith))
  have hpa' : p + 2 * a - 2 ≤ 0 := by linarith
  set F : ℂ → ENNReal := fun z => ENNReal.ofReal (‖u z‖ ^ p * (1 + ‖z‖ ^ 2) ^ (-a)) with hF
  have hI : ∫⁻ z, F z < ⊤ := by
    have h1 := lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.coe_lt_top (fI_fin p b (by linarith)))
    unfold OMA.S_mo_347042.wInt at h1
    rw [Measure.restrict_univ] at h1
    exact h1
  set ν := volume.withDensity F with hν
  let S : ℕ → Set ℂ := fun n => {z | (n : ℝ) ≤ ‖z‖}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_const measurable_norm
  have hten : Tendsto (ν ∘ S) atTop (𝓝 (ν (⋂ n, S n))) := by
    apply tendsto_measure_iInter_atTop (fun n => (hSm n).nullMeasurableSet)
    · intro m n hmn z hz
      exact le_trans (Nat.cast_le.2 hmn) (show (n : ℝ) ≤ ‖z‖ from hz)
    · refine ⟨0, ?_⟩
      rw [hν, withDensity_apply _ (hSm 0)]
      refine ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hI)
  have hempty : (⋂ n, S n) = ∅ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, fun h => absurd (lt_of_le_of_lt h hn) (lt_irrefl _)⟩
  rw [hempty, measure_empty] at hten
  obtain ⟨M, hM1, hM⟩ := fd_bound
  set V1 := (volume (closedBall (0 : ℂ) 1)).toReal with hV1
  have hV1pos : 0 < V1 := ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne'
    measure_closedBall_lt_top.ne
  set δ : ℝ := 1 / (8 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  set A : ℝ := M * δ ^ (1 - p) * 5 ^ a with hA
  have hA0 : 0 < A := by positivity
  have hε : (0 : ENNReal) < ENNReal.ofReal (V1 / (4 * A)) := by
    rw [ENNReal.ofReal_pos]; positivity
  have hev := ((tendsto_order.1 hten).2 _ hε).and (eventually_ge_atTop 1)
  obtain ⟨n, hn, hn1⟩ := hev.exists
  set R : ℝ := (n : ℝ) with hRdef
  have hR : 1 ≤ R := by rw [hRdef]; exact_mod_cast hn1
  have hR0 : 0 < R := by linarith
  have hw := hweak (phi R) (phi_test R hR0)
  rw [int_fI R hR] at hw
  have hnorm : V1 = ‖∫ z, u z * OMA.S_mo_347042.dbar (phi R) z‖ := by
    rw [hw, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV1pos]
  have hle := norm_integral_le_lintegral_norm (μ := volume)
    (fun z => u z * OMA.S_mo_347042.dbar (phi R) z)
  rw [← hnorm] at hle
  set B : ℝ := M * δ / R ^ 2 with hB
  have hpt : ∀ z, ENNReal.ofReal ‖u z * OMA.S_mo_347042.dbar (phi R) z‖ ≤
      ENNReal.ofReal A * (S n).indicator F z +
        (closedBall (0 : ℂ) (2 * R)).indicator (fun _ => ENNReal.ofReal B) z := by
    intro z
    obtain ⟨hb1, hb2⟩ := dbar_phi R hR0 M hM z
    by_cases hz : ‖z‖ < R ∨ 2 * R < ‖z‖
    · rw [hb2 hz, mul_zero, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
    · push Not at hz
      have hzS : z ∈ S n := by
        show (n : ℝ) ≤ ‖z‖
        rw [← hRdef]; exact hz.1
      have hzB : z ∈ closedBall (0 : ℂ) (2 * R) := by simpa using hz.2
      rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzB, hF]
      dsimp only
      rw [← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul]
      have := pw p a M δ R ‖z‖ ‖u z‖ ‖OMA.S_mo_347042.dbar (phi R) z‖ hp hpa' ha.le
        (by linarith) hδ0 hR hz.2 (norm_nonneg _) (norm_nonneg _) hb1
      rw [hA, hB]
      linarith
  have hint : ∫⁻ z, ENNReal.ofReal ‖u z * OMA.S_mo_347042.dbar (phi R) z‖ ≤
      ENNReal.ofReal A * ν (S n) + ENNReal.ofReal B * volume (closedBall (0 : ℂ) (2 * R)) := by
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal A * (S n).indicator F z +
          (closedBall (0 : ℂ) (2 * R)).indicator (fun _ => ENNReal.ofReal B) z) := lintegral_mono hpt
      _ = (∫⁻ z, ENNReal.ofReal A * (S n).indicator F z) +
          ∫⁻ z, (closedBall (0 : ℂ) (2 * R)).indicator (fun _ => ENNReal.ofReal B) z :=
          lintegral_add_right _ (measurable_const.indicator measurableSet_closedBall)
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (hSm n),
            lintegral_indicator_const measurableSet_closedBall, hν, withDensity_apply _ (hSm n)]
  have hvol : volume (closedBall (0 : ℂ) (2 * R)) = ENNReal.ofReal ((2 * R) ^ 2) * ENNReal.ofReal V1 := by
    rw [Measure.addHaar_closedBall' volume (0 : ℂ) (by linarith), Complex.finrank_real_complex, hV1,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h1 : ENNReal.ofReal A * ν (S n) < ENNReal.ofReal (V1 / 4) := by
    calc ENNReal.ofReal A * ν (S n) < ENNReal.ofReal A * ENNReal.ofReal (V1 / (4 * A)) :=
          by rw [mul_comm (ENNReal.ofReal A), mul_comm (ENNReal.ofReal A)]
             exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hA0).ne' ENNReal.ofReal_ne_top hn
      _ = ENNReal.ofReal (V1 / 4) := by
          rw [← ENNReal.ofReal_mul hA0.le]; congr 1; field_simp
  have h2 : ENNReal.ofReal B * volume (closedBall (0 : ℂ) (2 * R)) = ENNReal.ofReal (V1 / 2) := by
    rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hB, hδ]; field_simp; ring
  have h3 : ∫⁻ z, ENNReal.ofReal ‖u z * OMA.S_mo_347042.dbar (phi R) z‖ <
      ENNReal.ofReal (3 * V1 / 4) := by
    calc _ ≤ _ := hint
      _ < ENNReal.ofReal (V1 / 4) + ENNReal.ofReal (V1 / 2) := by
          rw [h2]; exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top h1
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have h4 := ENNReal.toReal_lt_of_lt_ofReal h3
  linarith

end OMA.W256B

theorem OMA.solution : type_of% @OMA.S_mo_347042.main := by
  intro p hp _ a ha hpa b C
  exact OMA.W256B.key p a b C hp ha hpa
