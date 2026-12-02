import OMAStatements.S_mo_302389
import Mathlib

namespace OMA.W287_302389

open OMA.S_mo_302389

theorem disk_comb {r a b u1 v1 u2 v2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : u1 ^ 2 + v1 ^ 2 ≤ r ^ 2) (h2 : u2 ^ 2 + v2 ^ 2 ≤ r ^ 2) :
    (a * u1 + b * u2) ^ 2 + (a * v1 + b * v2) ^ 2 ≤ r ^ 2 := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (u1 - u2), sq_nonneg (v1 - v2),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u1 - u2)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v1 - v2))]

theorem torus_closed (R r : ℝ) : IsClosed (torus R r) :=
  isClosed_le (by fun_prop) continuous_const

theorem body_closed (R r : ℝ) : IsClosed (body R r) :=
  (torus_closed R r).inter (isClosed_le (by fun_prop) continuous_const)

theorem body_compact (R r : ℝ) (hr : 0 < r) : IsCompact (body R r) := by
  apply Metric.isCompact_of_isClosed_isBounded (body_closed R r)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|R| + r, ?_⟩
  intro p hp
  have ht : (‖p.2‖ - R) ^ 2 + p.1 ^ 2 ≤ r ^ 2 := hp.1
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]
    have : |p.1| ≤ r := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (‖p.2‖ - R)]
    linarith [abs_nonneg R]
  · have h1 : ‖p.2‖ - R ≤ r := by nlinarith [sq_nonneg p.1, sq_nonneg (‖p.2‖ - R - r)]
    linarith [le_abs_self R]

theorem body_convex (R r : ℝ) : Convex ℝ (body R r) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨h1, z1⟩ := p
  obtain ⟨h2, z2⟩ := q
  have T1 : (‖z1‖ - R) ^ 2 + h1 ^ 2 ≤ r ^ 2 := hp.1
  have C1 : (z1.re - R) ^ 2 + h1 ^ 2 ≤ r ^ 2 := hp.2
  have T2 : (‖z2‖ - R) ^ 2 + h2 ^ 2 ≤ r ^ 2 := hq.1
  have C2 : (z2.re - R) ^ 2 + h2 ^ 2 ≤ r ^ 2 := hq.2
  have hz : (a • (h1, z1) + b • (h2, z2) : ℝ × ℂ) = (a * h1 + b * h2, a • z1 + b • z2) := by
    simp
  rw [hz]
  have hre : (a • z1 + b • z2).re - R = a * (z1.re - R) + b * (z2.re - R) := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have : R = a * R + b * R := by rw [← add_mul, hab, one_mul]
    linarith
  have hC : ((a • z1 + b • z2).re - R) ^ 2 + (a * h1 + b * h2) ^ 2 ≤ r ^ 2 := by
    rw [hre]; exact disk_comb ha hb hab C1 C2
  have hA : (a * (‖z1‖ - R) + b * (‖z2‖ - R)) ^ 2 + (a * h1 + b * h2) ^ 2 ≤ r ^ 2 :=
    disk_comb ha hb hab T1 T2
  have hup : ‖a • z1 + b • z2‖ - R ≤ a * (‖z1‖ - R) + b * (‖z2‖ - R) := by
    have := norm_add_le (a • z1) (b • z2)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
    have : R = a * R + b * R := by rw [← add_mul, hab, one_mul]
    linarith
  have hlo : (a • z1 + b • z2).re - R ≤ ‖a • z1 + b • z2‖ - R := by
    linarith [Complex.re_le_norm (a • z1 + b • z2)]
  refine ⟨?_, hC⟩
  show (‖a • z1 + b • z2‖ - R) ^ 2 + (a * h1 + b * h2) ^ 2 ≤ r ^ 2
  rcases le_total 0 (‖a • z1 + b • z2‖ - R) with hx | hx
  · have : (‖a • z1 + b • z2‖ - R) ^ 2 ≤ (a * (‖z1‖ - R) + b * (‖z2‖ - R)) ^ 2 :=
      pow_le_pow_left₀ hx hup 2
    linarith
  · have : (‖a • z1 + b • z2‖ - R) ^ 2 ≤ ((a • z1 + b • z2).re - R) ^ 2 := by
      nlinarith
    linarith

theorem body_interior (R r : ℝ) (hr : 0 < r) (hR : 0 ≤ R) : (interior (body R r)).Nonempty := by
  refine ⟨((0 : ℝ), (R : ℂ)), ?_⟩
  have hU : IsOpen ({p : ℝ × ℂ | (‖p.2‖ - R) ^ 2 + p.1 ^ 2 < r ^ 2} ∩
      {p : ℝ × ℂ | (p.2.re - R) ^ 2 + p.1 ^ 2 < r ^ 2}) :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  refine interior_maximal ?_ hU ?_
  · intro p hp
    simp only [body, torus, Set.mem_inter_iff, Set.mem_setOf_eq] at hp ⊢
    exact ⟨hp.1.le, hp.2.le⟩
  constructor
  · show (‖((R : ℂ))‖ - R) ^ 2 + (0 : ℝ) ^ 2 < r ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    nlinarith
  · show ((R : ℂ).re - R) ^ 2 + (0 : ℝ) ^ 2 < r ^ 2
    simp only [Complex.ofReal_re, sub_self]; nlinarith

/-- the planar step: a convex subset of the annulus has area at most the cap -/
theorem slice_le (R r h : ℝ) (hr : 0 < r) (hrR : r < R) (K : Set ℂ) (hK : Convex ℝ K)
    (hsub : K ⊆ {z | (‖z‖ - R) ^ 2 + h ^ 2 ≤ r ^ 2}) :
    MeasureTheory.volume K ≤
      MeasureTheory.volume {z : ℂ | (‖z‖ - R) ^ 2 + h ^ 2 ≤ r ^ 2 ∧
        (z.re - R) ^ 2 + h ^ 2 ≤ r ^ 2} := by
  rcases K.eq_empty_or_nonempty with hKe | ⟨k0, hk0⟩
  · rw [hKe]; simp
  have hh : h ^ 2 ≤ r ^ 2 := by
    have := hsub hk0
    simp only [Set.mem_setOf_eq] at this
    nlinarith [sq_nonneg (‖k0‖ - R)]
  set s := Real.sqrt (r ^ 2 - h ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = r ^ 2 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hsr : s ≤ r := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg h]
  have hann : ∀ z ∈ K, |‖z‖ - R| ≤ s := by
    intro z hz
    have := hsub hz
    simp only [Set.mem_setOf_eq] at this
    rw [hs]
    apply Real.abs_le_sqrt
    linarith
  -- separation from the open inner disk
  have hdisj : Disjoint (Metric.ball (0 : ℂ) (R - s)) K := by
    rw [Set.disjoint_left]
    intro z hz hzK
    have := hann z hzK
    rw [Metric.mem_ball, dist_zero_right] at hz
    have := (abs_le.mp this).1
    linarith
  obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball hK
    hdisj
  set w : ℂ := ⟨f 1, f Complex.I⟩ with hw
  have hf : ∀ z : ℂ, f z = (starRingEnd ℂ w * z).re := by
    intro z
    have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    simp [hw, smul_eq_mul]
    ring
  have hRs : 0 < R - s := by linarith
  have h0u : 0 < u := by
    have := hfu 0 (Metric.mem_ball_self hRs)
    simpa using this
  have hwne : w ≠ 0 := by
    intro hw0
    have := hfK k0 hk0
    rw [hf, hw0] at this
    simp at this
    linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  set v : ℂ := w / (‖w‖ : ℂ) with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwn, div_self hwn.ne']
  -- f on the direction v
  have hfv : ∀ t : ℝ, f ((t : ℂ) * v) = t * ‖w‖ := by
    intro t
    rw [hf, hv]
    have : starRingEnd ℂ w * ((t : ℂ) * (w / (‖w‖ : ℂ))) = ((t * ‖w‖ : ℝ) : ℂ) := by
      have hw2 : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; ring
      have hne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn.ne'
      field_simp
      push_cast at hw2 ⊢
      linear_combination (t : ℂ) * hw2
    rw [this, Complex.ofReal_re]
  have hbound : (R - s) * ‖w‖ ≤ u := by
    by_contra hcon
    push Not at hcon
    -- pick t slightly less than R - s
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, u / ‖w‖ < t ∧ t < R - s := by
      refine ⟨(u / ‖w‖ + (R - s)) / 2, ?_, ?_⟩
      · have : u / ‖w‖ < R - s := by rw [div_lt_iff₀ hwn]; linarith
        linarith
      · have : u / ‖w‖ < R - s := by rw [div_lt_iff₀ hwn]; linarith
        linarith
    have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg h0u.le hwn.le) ht1
    have hmem : (t : ℂ) * v ∈ Metric.ball (0 : ℂ) (R - s) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hvn, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht0]
      exact ht2
    have := hfu _ hmem
    rw [hfv] at this
    rw [div_lt_iff₀ hwn] at ht1
    linarith
  -- rotation
  have hvc : starRingEnd ℂ v ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_conj, hvn]
  set c : Circle := ⟨starRingEnd ℂ v, hvc⟩
  set g := rotation c
  have hg : ∀ z, g z = starRingEnd ℂ v * z := fun z => rotation_apply c z
  have hKsub : K ⊆ g ⁻¹' {z : ℂ | (‖z‖ - R) ^ 2 + h ^ 2 ≤ r ^ 2 ∧
      (z.re - R) ^ 2 + h ^ 2 ≤ r ^ 2} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hg]
    have hn : ‖starRingEnd ℂ v * z‖ = ‖z‖ := by rw [norm_mul, Complex.norm_conj, hvn, one_mul]
    have hre : (starRingEnd ℂ v * z).re * ‖w‖ = f z := by
      rw [hf, hv]
      have hne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwn.ne'
      have : starRingEnd ℂ (w / (‖w‖ : ℂ)) * z * (‖w‖ : ℂ) = starRingEnd ℂ w * z := by
        rw [map_div₀, Complex.conj_ofReal]; field_simp
      rw [← this, Complex.re_mul_ofReal]
    have hlow : R - s ≤ (starRingEnd ℂ v * z).re := by
      have := hfK z hz
      rw [← hre] at this
      have h2 : (R - s) * ‖w‖ ≤ (starRingEnd ℂ v * z).re * ‖w‖ := le_trans hbound this
      exact le_of_mul_le_mul_right h2 hwn
    have hupp : (starRingEnd ℂ v * z).re ≤ ‖z‖ := hn ▸ Complex.re_le_norm _
    have ha := abs_le.mp (hann z hz)
    rw [hn]
    constructor
    · nlinarith
    · nlinarith
  have hmeas : MeasurableSet {z : ℂ | (‖z‖ - R) ^ 2 + h ^ 2 ≤ r ^ 2 ∧
      (z.re - R) ^ 2 + h ^ 2 ≤ r ^ 2} :=
    show MeasurableSet ({z : ℂ | (‖z‖ - R) ^ 2 + h ^ 2 ≤ r ^ 2} ∩
      {z : ℂ | (z.re - R) ^ 2 + h ^ 2 ≤ r ^ 2}) from
    (IsClosed.inter (isClosed_le (f := fun z : ℂ => (‖z‖ - R) ^ 2 + h ^ 2) (by fun_prop)
      continuous_const)
      (isClosed_le (f := fun z : ℂ => (z.re - R) ^ 2 + h ^ 2) (by fun_prop)
      continuous_const)).measurableSet
  calc MeasureTheory.volume K ≤ MeasureTheory.volume (g ⁻¹' {z : ℂ | (‖z‖ - R) ^ 2 + h ^ 2 ≤ r ^ 2 ∧
      (z.re - R) ^ 2 + h ^ 2 ≤ r ^ 2}) := MeasureTheory.measure_mono hKsub
    _ = _ := (LinearIsometryEquiv.measurePreserving g).measure_preimage hmeas.nullMeasurableSet

end OMA.W287_302389

open OMA.W287_302389 in
theorem OMA.solution : type_of% @OMA.S_mo_302389.main := by
  intro R r hr hrR
  refine ⟨body_compact R r hr, body_convex R r, body_interior R r hr (by linarith), ?_⟩
  intro B hBc hBv _ hBt
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hbm : MeasurableSet (OMA.S_mo_302389.body R r) :=
    (body_closed R r).measurableSet
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hBm,
    MeasureTheory.Measure.prod_apply hbm]
  apply MeasureTheory.lintegral_mono
  intro h
  apply slice_le R r h hr hrR
  · intro x hx y hy a b ha hb hab
    have := hBv hx hy ha hb hab
    simp only [Set.mem_preimage]
    convert this using 1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  · intro z hz
    exact hBt hz
