import OMAStatements.S_mo_202779

namespace PartitionDistance

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bound of k for the density of one coordinate gives at most 2kr
probability in any interval of radius r. This is convenient even when the
partition itself is chosen adaptively from all coordinates. -/
def IntervalMassBound (μ : Measure Ω) (projection : Ω → ℝ) (k : ℝ) : Prop :=
  ∀ (center r : ℝ), 0 ≤ r →
    μ {ω | |projection ω - center| ≤ r} ≤ ENNReal.ofReal (2*k*r)

theorem small_distance {n : ℕ} (μ : Measure Ω)
    (projection loss : Ω → ℝ) (centers : Fin n → ℝ) (assigned : Ω → Fin n)
    (k r : ℝ) (hr : 0 ≤ r)
    (shape : IntervalMassBound μ projection k)
    (contractive : ∀ ω, |projection ω - centers (assigned ω)| ≤ loss ω) :
    μ {ω | loss ω ≤ r} ≤ ENNReal.ofReal (2*k*(n : ℝ)*r) := by
  let cells : Fin n → Set Ω := fun i => {ω | |projection ω - centers i| ≤ r}
  have included : {ω | loss ω ≤ r} ⊆ ⋃ i, cells i := by
    intro ω h
    exact mem_iUnion.mpr ⟨assigned ω, (contractive ω).trans h⟩
  have cover : μ {ω | loss ω ≤ r} ≤ ∑' i, μ (cells i) :=
    (measure_mono included).trans (measure_iUnion_le (μ := μ) cells)
  rw [tsum_fintype] at cover
  have summation :
      (∑ _i : Fin n, ENNReal.ofReal (2*k*r)) = ENNReal.ofReal (2*k*(n : ℝ)*r) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have factor : (2*k*(n : ℝ)*r) = (n : ℝ)*(2*k*r) := by ring
    rw [factor, ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)), ENNReal.ofReal_natCast]
  exact cover.trans ((Finset.sum_le_sum fun i _ => shape (centers i) r hr).trans summation.le)

theorem mean_lower {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (projection loss : Ω → ℝ) (centers : Fin n → ℝ) (assigned : Ω → Fin n)
    (k : ℝ) (hk : 0 < k) (shape : IntervalMassBound μ projection k)
    (measurableLoss : Measurable loss) (integrableLoss : Integrable loss μ)
    (pos : ∀ ω, 0 ≤ loss ω)
    (contractive : ∀ ω, |projection ω - centers (assigned ω)| ≤ loss ω) :
    1/(8*k*(n : ℝ)) ≤ ∫ ω, loss ω ∂μ := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := 1/(4*k*(n : ℝ))
  have rp : 0 < r := by positivity
  let near := {ω | loss ω ≤ r}
  have mnear : MeasurableSet near := measurableSet_le measurableLoss measurable_const
  have farMeas : MeasurableSet nearᶜ := mnear.compl
  have half : 2*k*(n : ℝ)*r = (1:ℝ)/2 := by dsimp [r]; field_simp [hk.ne', hnr.ne']; norm_num
  have small : μ near ≤ ENNReal.ofReal (1/2) := by
    rw [← half]
    exact small_distance μ projection loss centers assigned k r rp.le shape contractive
  have nearMass : μ.real near ≤ (1:ℝ)/2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) small
  have farMass : (1:ℝ)/2 ≤ μ.real nearᶜ := by
    rw [measureReal_compl mnear]
    have total : μ.real Set.univ = 1 := by simp [Measure.real_def]
    linarith
  have compare : (∫ ω, nearᶜ.indicator (fun _ => r) ω ∂μ) ≤ ∫ ω, loss ω ∂μ := by
    apply integral_mono ((integrable_const r).indicator farMeas) integrableLoss
    intro ω
    by_cases inFar : ω ∈ nearᶜ
    · have step : r < loss ω := lt_of_not_ge inFar
      simpa [inFar, Set.indicator_of_mem] using step.le
    · simpa [inFar] using pos ω
  rw [integral_indicator_const r farMeas, smul_eq_mul] at compare
  have lower := mul_le_mul_of_nonneg_right farMass rp.le
  have eq : (1:ℝ)/2*r = 1/(8*k*(n : ℝ)) := by dsimp [r]; ring
  rw [eq] at lower
  exact lower.trans compare

theorem square_of_mean_le {μ : Measure Ω} [IsProbabilityMeasure μ] (loss : Ω → ℝ)
    (h1 : Integrable loss μ) (h2 : Integrable (fun ω => (loss ω)^2) μ) :
    (∫ ω, loss ω ∂μ)^2 ≤ ∫ ω, (loss ω)^2 ∂μ := by
  let M := ∫ ω, loss ω ∂μ
  have quadratic : 0 ≤ ∫ ω, (loss ω - M)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have exp :
      (∫ ω, (loss ω - M)^2 ∂μ) =
        (∫ ω, (loss ω)^2 ∂μ) - M^2 := by
    calc
      _ = ∫ ω, (loss ω)^2 - (2*M)*loss ω + M^2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun _ => by ring
      _ = _ := by
        have split :
            (∫ ω, (loss ω)^2 - (2*M)*loss ω + M^2 ∂μ) =
              (∫ ω, (loss ω)^2 - (2*M)*loss ω ∂μ) + (∫ _ : Ω, M^2 ∂μ) :=
          integral_add (h2.sub (h1.const_mul (2*M))) (integrable_const _)
        have minus : (∫ ω, (loss ω)^2 - (2*M)*loss ω ∂μ) =
            (∫ ω, (loss ω)^2 ∂μ) - (∫ ω, (2*M)*loss ω ∂μ) :=
          integral_sub h2 (h1.const_mul (2*M))
        rw [split, minus, integral_const_mul]
        have total : μ.real Set.univ = 1 := by simp [Measure.real_def]
        rw [integral_const, total, one_smul]
        change _ - 2*M*M + M^2 = _ - M^2
        ring
  rw [exp] at quadratic
  exact sub_nonneg.mp quadratic

/-- A relative cost cross-evaluation follows from a lower bound on the
ordinary mean and an upper bound on each transport distance. -/
theorem compare_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ordinary squared : Ω → ℝ) (diameter factor : ℝ) (hf : 0 ≤ factor)
    (ordinary_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ordinary ω)
    (ordinary_upper : ∀ᵐ ω ∂μ, ordinary ω ≤ diameter)
    (l1 : Integrable ordinary μ) (l2 : Integrable (fun ω => (ordinary ω)^2) μ)
    (r1 : Integrable squared μ) (r2 : Integrable (fun ω => (squared ω)^2) μ)
    (ordinaryOrdering : (∫ ω, ordinary ω ∂μ) ≤ ∫ ω, squared ω ∂μ)
    (lossOrdering : (∫ ω, (squared ω)^2 ∂μ) ≤ ∫ ω, (ordinary ω)^2 ∂μ)
    (lower : diameter ≤ factor * (∫ ω, ordinary ω ∂μ)) :
    (∫ ω, squared ω ∂μ)^2 ≤ factor * (∫ ω, ordinary ω ∂μ)^2 ∧
      (∫ ω, (ordinary ω)^2 ∂μ) ≤ factor * (∫ ω, (squared ω)^2 ∂μ) := by
  have j2 := square_of_mean_le squared r1 r2
  have eps : (∫ ω, (ordinary ω)^2 ∂μ) ≤ diameter * (∫ ω, ordinary ω ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae l2 (l1.const_mul diameter)
    filter_upwards [ordinary_nonneg, ordinary_upper] with ω hω hcap
    nlinarith [mul_nonneg hω (sub_nonneg.mpr hcap)]
  have nonneg : 0 ≤ ∫ ω, ordinary ω ∂μ := integral_nonneg_of_ae ordinary_nonneg
  have dBound := mul_le_mul_of_nonneg_right lower nonneg
  constructor
  · calc
      _ ≤ _ := j2
      _ ≤ _ := lossOrdering
      _ ≤ _ := eps
      _ ≤ _ := by nlinarith
  · have squares := pow_le_pow_left₀ nonneg ordinaryOrdering 2
    calc
      _ ≤ _ := eps
      _ ≤ factor * (∫ ω, ordinary ω ∂μ)^2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (squares.trans j2) hf


end PartitionDistance

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PartitionDistance

variable {Ω : Type*} [MeasurableSpace Ω]

theorem mean_lower_layer_cake {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (projection loss : Ω → ℝ) (centers : Fin n → ℝ) (assigned : Ω → Fin n)
    (k D : ℝ) (hk : 0 < k) (hD : 0 ≤ D) (shape : IntervalMassBound μ projection k)
    (measurableLoss : Measurable loss) (integrableLoss : Integrable loss μ)
    (pos : ∀ ω, 0 ≤ loss ω) (cap : ∀ᵐ ω ∂μ, loss ω ≤ D)
    (contractive : ∀ ω, |projection ω - centers (assigned ω)| ≤ loss ω) :
    1/(4*k*(n : ℝ)) ≤ ∫ ω, loss ω ∂μ := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let coef : ℝ := 2*k*(n : ℝ)
  have coefPos : 0 < coef := by positivity
  let cutoff := 1/coef
  have cutoffPos : 0 < cutoff := by positivity
  let tail : ℝ → ℝ := fun t => μ.real {ω | t ≤ loss ω}
  have total : μ.real Set.univ = 1 := by simp [Measure.real_def]
  have cutoff_le : cutoff ≤ D := by
    have small := small_distance μ projection loss centers assigned k D hD shape contractive
    have allNear : {ω | loss ω ≤ D} =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [cap] with ω hw
      exact propext (iff_true_intro hw)
    change μ {ω | loss ω ≤ D} ≤ ENNReal.ofReal (coef*D) at small
    rw [measure_congr allNear] at small
    have one : 1 ≤ coef*D := by
      simpa [Measure.real_def] using
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg coefPos.le hD) small
    exact (div_le_iff₀ coefPos).2 (by simpa [mul_comm] using one)
  have tail_bound (t : ℝ) (t0 : 0 ≤ t) : 1-coef*t ≤ tail t := by
    let near := {ω | loss ω ≤ t}
    have mnear : MeasurableSet near := measurableSet_le measurableLoss measurable_const
    have small : μ near ≤ ENNReal.ofReal (coef*t) :=
      small_distance μ projection loss centers assigned k t t0 shape contractive
    have realSmall : μ.real near ≤ coef*t :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg coefPos.le t0) small
    have complement : μ.real nearᶜ = 1-μ.real near := by rw [measureReal_compl mnear, total]
    have included : nearᶜ ⊆ {ω | t ≤ loss ω} := by
      intro ω h
      change ¬loss ω ≤ t at h
      exact (lt_of_not_ge h).le
    exact (by linarith : 1-coef*t ≤ μ.real nearᶜ).trans (measureReal_mono included)
  have tailMeas : Measurable tail := by
    apply Antitone.measurable
    intro x y hxy
    exact measureReal_mono (fun ω hy => hxy.trans hy)
  have tailInt : IntegrableOn tail (Ioc 0 D) volume := by
    let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 D)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    apply Integrable.of_bound tailMeas.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro t
    have bounded : tail t ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
    have n : 0 ≤ tail t := ENNReal.toReal_nonneg
    simpa only [total, Real.norm_eq_abs, abs_of_nonneg n] using bounded
  have prefixBound : (∫ t in Ioc 0 cutoff, tail t) ≤ ∫ t in Ioc 0 D, tail t :=
    setIntegral_mono_set tailInt (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans cutoff_le⟩)
  have integralLine : IntervalIntegrable (fun t : ℝ => 1-coef*t) volume 0 cutoff :=
    (by fun_prop : Continuous fun t : ℝ => 1-coef*t).intervalIntegrable _ _
  have below : (∫ t in Ioc 0 cutoff, (1-coef*t)) ≤ ∫ t in Ioc 0 cutoff, tail t := by
    apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le cutoffPos.le).1 integralLine)
      (tailInt.mono_set (Ioc_subset_Ioc_right cutoff_le))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact tail_bound t ht.1.le
  have eval : (∫ t in Ioc 0 cutoff, (1-coef*t)) = 1/(4*k*(n : ℝ)) := by
    have split :
        (∫ t in (0:ℝ)..cutoff, (1-coef*t)) =
          (∫ _t in (0:ℝ)..cutoff, (1:ℝ)) - (∫ t in (0:ℝ)..cutoff, coef*t) :=
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_of_le cutoffPos.le, split,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, smul_eq_mul, mul_one]
    dsimp [cutoff, coef]
    field_simp [hk.ne', hnr.ne']
    norm_num
  rw [eval] at below
  rw [integrableLoss.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall pos) cap]
  exact below.trans prefixBound


end PartitionDistance

/-!
An auxiliary bound for the planar partition problem at
https://mathoverflow.net/questions/202779.

In orthonormal coordinates a compact convex planar set has nonempty interval
slices on its projected interval. Convexity combines their lower endpoints and
their upper endpoints, yielding concavity of slice length. Fubini identifies
the length function, extended by zero outside its interval, as the projected
density of area. For an area-one region its normalized integral is one.
-/

open MeasureTheory Set
open scoped Interval

namespace OMA.ConcaveProjection

/-- A concave function lies above its chord on any closed interval. -/
private theorem chord_integral_le {a b : ℝ} (h : a ≤ b) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc a b) g) (hint : IntervalIntegrable g volume a b) :
    (b - a) * (g a + g b) / 2 ≤ ∫ x in a..b, g x := by
  rcases h.eq_or_lt with rfl | hab
  · simp
  have hwidth : 0 < b - a := sub_pos.mpr hab
  let slope := (g b - g a) / (b - a)
  let chord := fun x : ℝ => g a + slope * (x - a)
  have hlinear : Continuous (fun x : ℝ => x - a) := continuous_id.sub continuous_const
  have hconst : IntervalIntegrable (fun _ : ℝ => g a) volume a b := continuous_const.intervalIntegrable a b
  have hscaled : IntervalIntegrable (fun x : ℝ => slope * (x - a)) volume a b :=
    (continuous_const.mul hlinear).intervalIntegrable a b
  have hchord_int : IntervalIntegrable chord volume a b := hconst.add hscaled
  have hchord_value : (∫ x in a..b, chord x) = (b - a) * (g a + g b) / 2 := by
    change (∫ x in a..b, g a + slope * (x - a)) = _
    have hid : IntervalIntegrable (fun x : ℝ => x) volume a b :=
      continuous_id.intervalIntegrable a b
    have ha : IntervalIntegrable (fun _ : ℝ => a) volume a b :=
      continuous_const.intervalIntegrable a b
    rw [intervalIntegral.integral_add hconst hscaled, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hid ha, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [slope]
    field_simp [hwidth.ne']
    ring
  rw [← hchord_value]
  apply intervalIntegral.integral_mono_on hab.le hchord_int hint
  intro x hx
  let v := (x - a) / (b - a)
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hwidth.le
  have hv1 : v ≤ 1 := (div_le_one hwidth).mpr (sub_le_sub_right hx.2 a)
  have hweight : (1 - v) + v = 1 := sub_add_cancel 1 v
  have hconc := hg.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (sub_nonneg.mpr hv1) hv0 hweight
  simp only [smul_eq_mul] at hconc
  have harg : (1 - v) * a + v * b = x := by
    dsimp [v]
    field_simp [hwidth.ne']
    ring
  rw [harg] at hconc
  have hline : chord x = (1 - v) * g a + v * g b := by
    dsimp [chord, v, slope]
    ring
  exact hline.le.trans hconc

/-- A nonnegative concave density integrates to at least the area of the two
triangles beneath its graph. This inequality includes a peak at either endpoint. -/
theorem tent_integral_le {l r t : ℝ} {g : ℝ → ℝ}
    (ht : t ∈ Icc l r) (hg : ConcaveOn ℝ (Icc l r) g)
    (hnonneg : ∀ x ∈ Icc l r, 0 ≤ g x) (hint : IntervalIntegrable g volume l r) :
    (r - l) * g t / 2 ≤ ∫ x in l..r, g x := by
  have hlr := ht.1.trans ht.2
  have hleft : Icc l t ⊆ Icc l r := Icc_subset_Icc le_rfl ht.2
  have hright : Icc t r ⊆ Icc l r := Icc_subset_Icc ht.1 le_rfl
  have hlt : IntervalIntegrable g volume l t := hint.mono_set (by
    simpa only [uIcc_of_le ht.1, uIcc_of_le hlr] using hleft)
  have htr : IntervalIntegrable g volume t r := hint.mono_set (by
    simpa only [uIcc_of_le ht.2, uIcc_of_le hlr] using hright)
  have h₁ := chord_integral_le ht.1 (hg.subset hleft (convex_Icc l t)) hlt
  have h₂ := chord_integral_le ht.2 (hg.subset hright (convex_Icc t r)) htr
  have hl₀ := mul_nonneg (sub_nonneg.mpr ht.1) (hnonneg l (left_mem_Icc.mpr hlr))
  have hr₀ := mul_nonneg (sub_nonneg.mpr ht.2) (hnonneg r (right_mem_Icc.mpr hlr))
  rw [← intervalIntegral.integral_add_adjacent_intervals hlt htr]
  nlinarith only [h₁, h₂, hl₀, hr₀]

theorem density_le_two_div_width {l r t : ℝ} {g : ℝ → ℝ}
    (hlr : l < r) (ht : t ∈ Icc l r) (hg : ConcaveOn ℝ (Icc l r) g)
    (hnonneg : ∀ x ∈ Icc l r, 0 ≤ g x) (hnorm : (∫ x in l..r, g x) = 1) :
    g t ≤ 2 / (r - l) := by
  have hint : IntervalIntegrable g volume l r :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hnorm]; exact one_ne_zero)
  have htent := tent_integral_le ht hg hnonneg hint
  rw [hnorm] at htent
  apply (le_div_iff₀ (sub_pos.mpr hlr)).mpr
  nlinarith only [htent]

/-- Width is concave when the endpoints of each vertical slice are available. -/
theorem slice_width_concave {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {l r : ℝ} {lower upper : ℝ → ℝ}
    (hlo : ∀ x ∈ Icc l r, (x, lower x) ∈ K)
    (hhi : ∀ x ∈ Icc l r, (x, upper x) ∈ K)
    (hbounds : ∀ x ∈ Icc l r, ∀ y, (x, y) ∈ K → lower x ≤ y ∧ y ≤ upper x) :
    ConcaveOn ℝ (Icc l r) (fun x => upper x - lower x) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ Icc l r := (convex_Icc l r) hx hy ha hb hab
  have hlower : (a • x + b • y, a • lower x + b • lower y) ∈ K :=
    hK (hlo x hx) (hlo y hy) ha hb hab
  have hupper : (a • x + b • y, a • upper x + b • upper y) ∈ K :=
    hK (hhi x hx) (hhi y hy) ha hb hab
  have hlow := (hbounds _ hxy _ hlower).1
  have hhigh := (hbounds _ hxy _ hupper).2
  simp only [smul_eq_mul] at hlow hhigh ⊢
  linarith only [hlow, hhigh]

end OMA.ConcaveProjection

/-!
The first-coordinate marginal of Lebesgue area on a compact planar convex body
has a density bounded by twice the reciprocal projection width. Rotating to a
chosen orthonormal coordinate system gives the corresponding geometric bound.
-/

open MeasureTheory Set
open scoped ENNReal Interval

namespace OMA.ConcaveProjection

private def slice (K : Set (ℝ × ℝ)) (t : ℝ) : Set ℝ := Prod.mk t ⁻¹' K

private theorem slice_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) (t : ℝ) :
    IsCompact (slice K t) := by
  have hc : IsCompact (K ∩ Prod.fst ⁻¹' ({t} : Set ℝ)) :=
    hK.inter_right (isClosed_singleton.preimage continuous_fst)
  have himage := hc.image continuous_snd
  convert himage using 1
  ext y
  constructor
  · intro hy
    exact ⟨(t, y), ⟨hy, rfl⟩, rfl⟩
  · rintro ⟨⟨x, z⟩, ⟨hKmem, hx⟩, hz⟩
    change x = t at hx
    change z = y at hz
    subst x
    subst z
    exact hKmem

private theorem slice_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (t : ℝ) :
    Convex ℝ (slice K t) := by
  intro x hx y hy a b ha hb hab
  have hpoint : (a • t + b • t, a • x + b • y) ∈ K := hK hx hy ha hb hab
  rw [← add_smul, hab, one_smul] at hpoint
  exact hpoint

private theorem slice_nonempty {K : Set (ℝ × ℝ)} {l r t : ℝ}
    (hproj : Prod.fst '' K = Icc l r) (ht : t ∈ Icc l r) : (slice K t).Nonempty := by
  rw [← hproj] at ht
  obtain ⟨⟨x, y⟩, hxy, hxt⟩ := ht
  change x = t at hxt
  subst x
  exact ⟨y, hxy⟩

private theorem slice_empty {K : Set (ℝ × ℝ)} {l r t : ℝ}
    (hproj : Prod.fst '' K = Icc l r) (ht : t ∉ Icc l r) : slice K t = ∅ := by
  apply Subset.antisymm _ (empty_subset _)
  intro y hy
  exact (ht (hproj ▸ ⟨(t,y), hy, rfl⟩)).elim

private theorem slice_Icc {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    {l r t : ℝ} (hproj : Prod.fst '' K = Icc l r) (ht : t ∈ Icc l r) :
    slice K t = Icc (sInf (slice K t)) (sSup (slice K t)) := by
  have hcompact := slice_compact hc t
  have hne := slice_nonempty hproj ht
  apply Subset.antisymm
  · intro y hy
    exact ⟨csInf_le hcompact.bddBelow hy, le_csSup hcompact.bddAbove hy⟩
  · exact ((convex_iff_ordConnected.mp (slice_convex hv t)).out
      (hcompact.sInf_mem hne) (hcompact.sSup_mem hne))

theorem compact_convex_area_projection {K : Set (ℝ × ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) {l r : ℝ} (hlr : l < r)
    (hproj : Prod.fst '' K = Icc l r) (harea : volume K = 1) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 2 / (r - l)) ∧
      (∫ t in l..r, g t) = 1 ∧
      ∀ U : Set ℝ, MeasurableSet U →
        volume (K ∩ Prod.fst ⁻¹' U) = ∫⁻ t in U, ENNReal.ofReal (g t) := by
  let f : ℝ → ℝ≥0∞ := fun t => volume (slice K t)
  let g : ℝ → ℝ := fun t => (f t).toReal
  let lower : ℝ → ℝ := fun t => sInf (slice K t)
  let upper : ℝ → ℝ := fun t => sSup (slice K t)
  have hK := hc.measurableSet
  have hf : Measurable f := measurable_measure_prodMk_left hK
  have hf_finite (t : ℝ) : f t < ∞ := (slice_compact hc t).measure_lt_top
  have hnonneg (t : ℝ) : 0 ≤ g t := ENNReal.toReal_nonneg
  have hzero (t : ℝ) (ht : t ∉ Icc l r) : g t = 0 := by
    change (volume (slice K t)).toReal = 0
    rw [slice_empty hproj ht, measure_empty, ENNReal.toReal_zero]
  have hwidth (t : ℝ) (ht : t ∈ Icc l r) : g t = upper t - lower t := by
    have hlow_mem := (slice_compact hc t).sInf_mem (slice_nonempty hproj ht)
    have hle : lower t ≤ upper t := le_csSup (slice_compact hc t).bddAbove hlow_mem
    change (volume (slice K t)).toReal = _
    rw [slice_Icc hc hv hproj ht, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hconc : ConcaveOn ℝ (Icc l r) g := by
    have hwidth_conc := slice_width_concave hv
      (fun t ht => (slice_compact hc t).sInf_mem (slice_nonempty hproj ht))
      (fun t ht => (slice_compact hc t).sSup_mem (slice_nonempty hproj ht))
      (fun t _ y hy => ⟨csInf_le (slice_compact hc t).bddBelow hy,
        le_csSup (slice_compact hc t).bddAbove hy⟩)
    exact hwidth_conc.congr (fun t ht => (hwidth t ht).symm)
  have hnorm : (∫ t in l..r, g t) = 1 := by
    rw [intervalIntegral.integral_of_le hlr.le, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    change (∫ t, (f t).toReal) = 1
    rw [integral_toReal hf.aemeasurable (Filter.Eventually.of_forall hf_finite)]
    have hprod : (volume : Measure ℝ).prod volume K = ∫⁻ t, f t :=
      Measure.prod_apply hK
    rw [← hprod]
    change (volume K).toReal = 1
    rw [harea, ENNReal.toReal_one]
  refine ⟨g, hf.ennreal_toReal, ?_, hnorm, ?_⟩
  · intro t
    refine ⟨hnonneg t, ?_⟩
    by_cases ht : t ∈ Icc l r
    · exact density_le_two_div_width hlr ht hconc (fun t _ => hnonneg t) hnorm
    · rw [hzero t ht]
      exact div_nonneg (by norm_num) (sub_nonneg.mpr hlr.le)
  · intro U hU
    have hUproj : MeasurableSet (K ∩ Prod.fst ⁻¹' U) := hK.inter (measurable_fst hU)
    change (volume : Measure ℝ).prod volume (K ∩ Prod.fst ⁻¹' U) = _
    rw [Measure.prod_apply hUproj, ← lintegral_indicator hU]
    apply lintegral_congr
    intro t
    classical
    have hstrip : Prod.mk t ⁻¹' (K ∩ Prod.fst ⁻¹' U) =
        if t ∈ U then slice K t else ∅ := by
      by_cases ht : t ∈ U <;> ext y <;> simp [slice, ht]
    rw [hstrip]
    by_cases ht : t ∈ U
    · simp only [ht, if_true, Set.indicator_of_mem]
      exact (ENNReal.ofReal_toReal (hf_finite t).ne).symm
    · simp [ht]

theorem compact_convex_strip_mass_le {K : Set (ℝ × ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) {l r : ℝ} (hlr : l < r)
    (hproj : Prod.fst '' K = Icc l r) (harea : volume K = 1)
    {U : Set ℝ} (hU : MeasurableSet U) :
    volume (K ∩ Prod.fst ⁻¹' U) ≤ ENNReal.ofReal (2 / (r - l)) * volume U := by
  obtain ⟨g, _, hbounded, _, hmass⟩ := compact_convex_area_projection hc hv hlr hproj harea
  rw [hmass U hU]
  calc
    _ ≤ ∫⁻ _ in U, ENNReal.ofReal (2 / (r - l)) :=
      lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hbounded t).2)
    _ = _ := setLIntegral_const U _

end OMA.ConcaveProjection

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PartitionDistance

noncomputable section

theorem projection_contracts (x y : ℝ × ℝ) :
    |x.1-y.1| ≤ planarDistance x y := by
  unfold planarDistance
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  linarith [sq_nonneg (x.2-y.2)]

theorem measurable_assignedDistance {n : ℕ} (centers : Fin n → ℝ × ℝ)
    (assign : ℝ × ℝ → Fin n) (ha : Measurable assign) :
    Measurable (assignedDistance centers assign) := by
  have hc := (measurable_of_countable centers).comp ha
  unfold assignedDistance planarDistance
  apply Real.continuous_sqrt.measurable.comp
  fun_prop

theorem region_interval_bound {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hcv : Convex ℝ K)
    (l r : ℝ) (hlr : l < r) (project : Prod.fst '' K = Icc l r)
    (area : volume K = 1) : IntervalMassBound (volume.restrict K) Prod.fst (2/(r-l)) := by
  intro center radius hr
  let J := Icc (center-radius) (center+radius)
  have set_eq : {x : ℝ × ℝ | |x.1-center| ≤ radius} = Prod.fst ⁻¹' J := by
    ext x
    change (|x.1-center| ≤ radius) ↔ (center-radius ≤ x.1 ∧ x.1 ≤ center+radius)
    rw [abs_le]
    constructor <;> intro ⟨a,b⟩ <;> constructor <;> linarith
  have measureSet : MeasurableSet (Prod.fst ⁻¹' J : Set (ℝ × ℝ)) :=
    measurable_fst measurableSet_Icc
  rw [set_eq, Measure.restrict_apply measureSet, Set.inter_comm]
  have h := OMA.ConcaveProjection.compact_convex_strip_mass_le hc hcv hlr project area
    (show MeasurableSet J from measurableSet_Icc)
  have volumeJ : volume J = ENNReal.ofReal (2*radius) := by
    dsimp [J]
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [volumeJ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/(r-l))] at h
  convert h using 2
  ring

/-- By choosing coordinates along a diameter, the projection width equals
a common distance bound for an entire planar convex region. The two
objective inequalities suffice for the conclusion, including two optima
among any fixed common family of equal-area assignments. -/
theorem planar_bounds {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hcv : Convex ℝ K)
    (l r : ℝ) (hlr : l < r) (project : Prod.fst '' K = Icc l r)
    (area : volume K = 1)
    (diameter : ∀ x ∈ K, ∀ y ∈ K, planarDistance x y ≤ r-l)
    (n : ℕ) (hn : 0 < n) (centers : Fin n → ℝ × ℝ) (inside : ∀ i, centers i ∈ K)
    (first second : ℝ × ℝ → Fin n) (mf : Measurable first) (ms : Measurable second)
    (optimalFirst : (∫ x in K, assignedDistance centers first x) ≤
      ∫ x in K, assignedDistance centers second x)
    (optimalSecond : (∫ x in K, (assignedDistance centers second x)^2) ≤
      ∫ x in K, (assignedDistance centers first x)^2) :
    (∫ x in K, assignedDistance centers second x) ≤
        Real.sqrt (8*(n : ℝ))*(∫ x in K, assignedDistance centers first x) ∧
      (∫ x in K, (assignedDistance centers first x)^2) ≤
        8*(n : ℝ)*(∫ x in K, (assignedDistance centers second x)^2) := by
  let D := r-l
  have hd : 0 < D := sub_pos.mpr hlr
  let μ : Measure (ℝ × ℝ) := volume.restrict K
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, area]⟩
  have cap (assign : ℝ × ℝ → Fin n) : ∀ᵐ x ∂μ, assignedDistance centers assign x ≤ D := by
    filter_upwards [ae_restrict_mem (μ:=volume) hc.isClosed.measurableSet] with x hx
    exact diameter x hx _ (inside (assign x))
  have positive (assign : ℝ × ℝ → Fin n) (x : ℝ × ℝ) :
      0 ≤ assignedDistance centers assign x := Real.sqrt_nonneg _
  have ints (assign : ℝ × ℝ → Fin n) (ma : Measurable assign) :
      Integrable (assignedDistance centers assign) μ ∧
      Integrable (fun x => (assignedDistance centers assign x)^2) μ := by
    have m := measurable_assignedDistance centers assign ma
    constructor
    · apply Integrable.of_bound m.aestronglyMeasurable D
      filter_upwards [cap assign] with x h
      simpa [Real.norm_eq_abs, abs_of_nonneg (positive assign x)] using h
    · apply Integrable.of_bound (m.pow_const 2).aestronglyMeasurable (D^2)
      filter_upwards [cap assign] with x h
      have hsq : 0 ≤ (assignedDistance centers assign x)^2 := sq_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hsq] using
        pow_le_pow_left₀ (positive assign x) h 2
  have shape : IntervalMassBound μ Prod.fst (2/D) := region_interval_bound hc hcv l r hlr project area
  have lb := mean_lower_layer_cake hn μ Prod.fst (assignedDistance centers first)
    (fun i => (centers i).1) first (2/D) D (by positivity) hd.le shape
    (measurable_assignedDistance centers first mf) (ints first mf).1 (positive first) (cap first)
    (fun x => projection_contracts x (centers (first x)))
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have numeric : 1/(4*(2/D)*(n : ℝ)) = D/(8*(n : ℝ)) := by
    field_simp [hd.ne', npos.ne']
    norm_num
  rw [numeric] at lb
  have scale : D ≤ (8*(n : ℝ)) * (∫ x, assignedDistance centers first x ∂μ) := by
    have line := (div_le_iff₀ (by positivity : 0 < 8*(n : ℝ))).1 lb
    simpa [mul_comm] using line
  have bounds := compare_moments μ (assignedDistance centers first) (assignedDistance centers second)
    D (8*(n : ℝ)) (by positivity) (Filter.Eventually.of_forall (positive first)) (cap first)
    (ints first mf).1 (ints first mf).2 (ints second ms).1 (ints second ms).2
    optimalFirst optimalSecond scale

  have firstNonneg : 0 ≤ ∫ x, assignedDistance centers first x ∂μ :=
    integral_nonneg (positive first)
  have secondNonneg : 0 ≤ ∫ x, assignedDistance centers second x ∂μ :=
    integral_nonneg (positive second)
  refine ⟨?_, bounds.2⟩
  apply (sq_le_sq₀ secondNonneg (mul_nonneg (Real.sqrt_nonneg _) firstNonneg)).1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact bounds.1


end

end PartitionDistance

theorem OMA.solution : type_of% @OMA.S_mo_202779.main :=
  @PartitionDistance.planar_bounds
