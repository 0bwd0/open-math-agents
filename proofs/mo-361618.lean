import OMAStatements.S_mo_361618
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open OMA.S_mo_361618

namespace BrownianClock

noncomputable section

def leftRail (H : ℝ) : ℝ := -(8 * Real.exp H)

def rightRail (H : ℝ) : ℝ := 2 * (H + 4)

def railBound (H : ℝ) : ℝ := max (-leftRail H) (rightRail H)

def roofLipschitz (H : ℝ) : ℝ := 2 * Real.exp (H + railBound H)

private theorem continuous_overlap : Continuous overlap :=
  continuous_id.min (continuous_const.sub continuous_id)

private theorem overlap_range (s : ℝ) (hs : s ∈ Icc 0 2) : 0 ≤ overlap s ∧ overlap s ≤ 1 := by
  refine ⟨le_min hs.1 (sub_nonneg.mpr hs.2), ?_⟩
  by_cases h : s ≤ 1
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private theorem continuous_intensity (h : ℝ → ℝ) (hh : Continuous h) (z : ℝ) : Continuous (intensity h z) :=
  Real.continuous_exp.comp (hh.add (continuous_const.mul continuous_overlap))

theorem continuous_roof (h : ℝ → ℝ) (hh : Continuous h) : Continuous (roof h) := by
  have hJoint : Continuous (Function.uncurry (intensity h)) :=
    Real.continuous_exp.comp ((hh.comp continuous_snd).add (continuous_fst.mul (continuous_overlap.comp continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint 0 2

theorem roof_strictMono (h : ℝ → ℝ) (hh : Continuous h) : StrictMono (roof h) := by
  intro z₁ z₂ hlt
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (continuous_intensity h hh z₁).continuousOn (continuous_intensity h hh z₂).continuousOn
  · intro s hs
    exact Real.exp_le_exp.mpr (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right hlt.le (overlap_range s ⟨hs.1.le, hs.2⟩).1))
  · refine ⟨1, by norm_num, ?_⟩
    simpa [intensity, overlap] using hlt

private theorem integral_exp_linear (k a b : ℝ) (hk : k ≠ 0) :
    (∫ s in a..b, Real.exp (k * s)) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have hd (s : ℝ) : HasDerivAt (fun y => Real.exp (k * y) / k) (Real.exp (k * s)) s := by
    have hExp := (((hasDerivAt_id s).const_mul k).exp).div_const k
    simpa [id_eq, mul_comm, hk] using hExp
  have hc : Continuous (fun s => Real.exp (k * s)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  ring

private theorem overlap_exp_integral (K : ℝ) (hK : 0 < K) :
    (∫ s in (0 : ℝ)..2, Real.exp (-K * overlap s)) ≤ 2 / K := by
  have hf : Continuous (fun s => Real.exp (-K * overlap s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_overlap)
  have h₁ : (∫ s in (0 : ℝ)..1, Real.exp (-K * overlap s)) = ∫ s in (0 : ℝ)..1, Real.exp (-K * s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    change Real.exp (-K * overlap s) = Real.exp (-K * s)
    unfold overlap
    rw [min_eq_left (by linarith [hs.2])]
  have h₂ : (∫ s in (1 : ℝ)..2, Real.exp (-K * overlap s)) = ∫ s in (0 : ℝ)..1, Real.exp (-K * s) := by
    calc
      _ = ∫ s in (1 : ℝ)..2, Real.exp (-K * (2 - s)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        intro s hs
        change Real.exp (-K * overlap s) = Real.exp (-K * (2 - s))
        unfold overlap
        rw [min_eq_right (by linarith [hs.1])]
      _ = _ := by
        simpa only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_left (a := (1 : ℝ)) (b := 2) (fun s => Real.exp (-K * s)) 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 2),
    h₁, h₂, integral_exp_linear (-K) 0 1 (neg_ne_zero.mpr hK.ne'), mul_one, mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-K) := Real.exp_pos _
  calc
    _ = (2 - 2 * Real.exp (-K)) / K := by field_simp [hK.ne']; ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hK).2 (by linarith)

theorem roof_left (h : ℝ → ℝ) (hh : Continuous h) (H : ℝ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) : roof h (leftRail H) ≤ 1 / 4 := by
  let K := 8 * Real.exp H
  have hK : 0 < K := by dsimp [K]; positivity
  have he : Continuous (fun s => Real.exp (-K * overlap s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_overlap)
  calc
    roof h (leftRail H) ≤ ∫ s in (0 : ℝ)..2, Real.exp H * Real.exp (-K * overlap s) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_intensity h hh (leftRail H)).intervalIntegrable _ _) ((continuous_const.mul he).intervalIntegrable _ _)
      intro s hs
      change Real.exp (h s + -K * overlap s) ≤ Real.exp H * Real.exp (-K * overlap s)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (add_le_add ((le_abs_self _).trans (hb s hs)) (le_refl _))
    _ = Real.exp H * (∫ s in (0 : ℝ)..2, Real.exp (-K * overlap s)) := intervalIntegral.integral_const_mul _ _
    _ ≤ Real.exp H * (2 / K) := mul_le_mul_of_nonneg_left (overlap_exp_integral K hK) (Real.exp_pos _).le
    _ = _ := by dsimp [K]; field_simp [(Real.exp_pos H).ne']; norm_num

theorem roof_right (h : ℝ → ℝ) (hh : Continuous h) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) : 2 ≤ roof h (rightRail H) := by
  have hRail : 0 ≤ rightRail H := by dsimp [rightRail]; linarith
  have hLower (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) : Real.exp 4 ≤ intensity h (rightRail H) s := by
    apply Real.exp_le_exp.mpr
    have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hhL := (abs_le.mp (hb s hs')).1
    have hO : (1 / 2 : ℝ) ≤ overlap s := le_min hs.1 (by linarith [hs.2])
    have hm := mul_le_mul_of_nonneg_left hO hRail
    dsimp [intensity, rightRail] at hm ⊢
    linarith
  have hInt : IntervalIntegrable (intensity h (rightRail H)) volume 0 2 :=
    (continuous_intensity h hh (rightRail H)).intervalIntegrable 0 2
  calc
    (2 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = ∫ _s in (1 / 2 : ℝ)..1, Real.exp 4 := by rw [intervalIntegral.integral_const]; norm_num
    _ ≤ ∫ s in (1 / 2 : ℝ)..1, intensity h (rightRail H) s :=
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const)
        ((continuous_intensity h hh _).intervalIntegrable _ _) hLower
    _ ≤ roof h (rightRail H) := intervalIntegral.integral_mono_interval (by norm_num)
      (by norm_num) (by norm_num) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hInt

theorem rail_abs (H z : ℝ) (hz : z ∈ Icc (leftRail H) (rightRail H)) : |z| ≤ railBound H := by
  apply abs_le.mpr
  refine ⟨?_, hz.2.trans (le_max_right _ _)⟩
  have h := neg_le_neg (le_max_left (-leftRail H) (rightRail H))
  exact (by simpa only [railBound, neg_neg] using h : -railBound H ≤ leftRail H).trans hz.1

private theorem exp_difference (a b : ℝ) : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
  rw [← Real.exp_add] at h
  have hEq : b + (a - b) = a := by ring
  rw [hEq] at h
  linarith

theorem roof_difference (h : ℝ → ℝ) (hh : Continuous h) (H u v : ℝ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H)
    (_hu : u ∈ Icc (leftRail H) (rightRail H)) (hv : v ∈ Icc (leftRail H) (rightRail H)) (huv : u ≤ v) :
    roof h v - roof h u ≤ roofLipschitz H * (v - u) := by
  have hs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
      intensity h v s - intensity h u s ≤ Real.exp (H + railBound H) * (v - u) := by
    have hOverlap := overlap_range s hs
    have hprod : v * overlap s ≤ railBound H := by
      calc
        v * overlap s ≤ |v| * overlap s := mul_le_mul_of_nonneg_right (le_abs_self _) hOverlap.1
        _ ≤ |v| := mul_le_of_le_one_right (abs_nonneg _) hOverlap.2
        _ ≤ _ := rail_abs H v hv
    have harg : h s + v * overlap s ≤ H + railBound H :=
      add_le_add ((le_abs_self _).trans (hb s hs)) hprod
    have hdelta : 0 ≤ (v - u) * overlap s := mul_nonneg (sub_nonneg.mpr huv) hOverlap.1
    have hle : (v - u) * overlap s ≤ v - u := mul_le_of_le_one_right (sub_nonneg.mpr huv) hOverlap.2
    unfold intensity
    calc
      _ ≤ Real.exp (h s + v * overlap s) * ((h s + v * overlap s) - (h s + u * overlap s)) := exp_difference _ _
      _ = Real.exp (h s + v * overlap s) * ((v - u) * overlap s) := by ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr harg) hle hdelta (Real.exp_pos _).le
  have huInt : IntervalIntegrable (intensity h u) volume 0 2 := (continuous_intensity h hh u).intervalIntegrable 0 2
  have hvInt : IntervalIntegrable (intensity h v) volume 0 2 := (continuous_intensity h hh v).intervalIntegrable 0 2
  unfold roof
  rw [← intervalIntegral.integral_sub hvInt huInt]
  have hFn : IntervalIntegrable (fun s => intensity h v s - intensity h u s) volume 0 2 := hvInt.sub huInt
  calc
    _ ≤ ∫ _s in (0 : ℝ)..2, Real.exp (H + railBound H) * (v - u) :=
      intervalIntegral.integral_mono_on (by norm_num) hFn intervalIntegrable_const hs
    _ = _ := by rw [intervalIntegral.integral_const]; simp [roofLipschitz, mul_assoc]

/-- Pushing a density lower bound through the Brownian middle-block mass gives a
uniform lower probability on every subinterval of the common output interval. -/
theorem roof_interval_minorization (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ℝ → ℝ)
    (hh : Continuous h) (H δ : ℝ) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H)
    (hDensity : ∀ x ∈ Icc (leftRail H) (rightRail H), ∀ y ∈ Icc (leftRail H) (rightRail H),
      x ≤ y → δ * (y - x) ≤ ν.real (Ioc x y)) :
    ∀ a ∈ Icc (1 : ℝ) 2, ∀ b ∈ Icc (1 : ℝ) 2, a ≤ b →
      δ / roofLipschitz H * (b - a) ≤ ν.real ((roof h) ⁻¹' Ioc a b) := by
  have hRail : leftRail H ≤ rightRail H := by
    unfold leftRail rightRail
    linarith [(Real.exp_pos H)]
  have hIVT := intermediate_value_Icc hRail (continuous_roof h hh).continuousOn
  have hL := roof_left h hh H hb
  have hR := roof_right h hh H hH hb
  intro a ha b hb' hab
  obtain ⟨x, hx, hax⟩ := hIVT (show a ∈ Icc (roof h (leftRail H)) (roof h (rightRail H)) from
    ⟨by linarith [ha.1], ha.2.trans hR⟩)
  obtain ⟨y, hy, hby⟩ := hIVT (show b ∈ Icc (roof h (leftRail H)) (roof h (rightRail H)) from
    ⟨by linarith [hb'.1], hb'.2.trans hR⟩)
  have hxy : x ≤ y := (roof_strictMono h hh).le_iff_le.mp (by rw [hax, hby]; exact hab)
  have hM : 0 < roofLipschitz H := by unfold roofLipschitz; positivity
  have hLips := roof_difference h hh H x y hb hx hy hxy
  rw [hax, hby] at hLips
  calc
    _ = δ * ((b - a) / roofLipschitz H) := by ring
    _ ≤ δ * (y - x) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hM).2 (by simpa [mul_comm] using hLips)) hδ
    _ ≤ ν.real (Ioc x y) := hDensity x hx y hy hxy
    _ ≤ _ := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      change a < roof h z ∧ roof h z ≤ b
      rw [← hax, ← hby]
      exact ⟨(roof_strictMono h hh) hz.1, (roof_strictMono h hh).monotone hz.2⟩

theorem joined_window_log (before bridge after : ℝ → ℝ) (hb₀ : bridge 0 = 0)
    (z s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
    joined before bridge after z (s + 1) - joined before bridge after z s =
      blockBase before bridge after s + z * overlap s := by
  by_cases h : s ≤ 1
  · have hMin : s ≤ 2 - s := by linarith
    by_cases hz : s = 0
    · subst s
      norm_num [joined, blockBase, overlap, hb₀]
    · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hz)
      have hN : ¬ s + 1 ≤ 1 := by linarith
      have hUpper : s + 1 ≤ 2 := by linarith
      simp only [joined, blockBase, overlap, h, hN, hUpper, if_true, if_false, min_eq_left hMin,
        add_sub_cancel_right]
      ring
  · have hn : 1 < s := lt_of_not_ge h
    have hMin : 2 - s ≤ s := by linarith
    have hFirst : ¬ s + 1 ≤ 1 := by linarith
    have hSecond : ¬ s + 1 ≤ 2 := by linarith
    simp only [joined, blockBase, overlap, h, hFirst, hSecond, hs.2, if_true, if_false, min_eq_right hMin]
    rw [show s + 1 - 2 = s - 1 by ring]
    ring

theorem block_mass_eq_roof (before bridge after : ℝ → ℝ) (hb₀ : bridge 0 = 0) (z : ℝ) :
    blockMass before bridge after z = roof (blockBase before bridge after) z := by
  unfold blockMass roof
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  intro s hs
  change Real.exp (joined before bridge after z (s + 1) - joined before bridge after z s) = _
  rw [joined_window_log before bridge after hb₀ z s hs]
  rfl

theorem continuous_blockBase (before bridge after : ℝ → ℝ) (hx : Continuous before)
    (hz : Continuous bridge) (hy : Continuous after) (hz₀ : bridge 0 = 0) (hy₀ : after 0 = 0) :
    Continuous (blockBase before bridge after) := by
  unfold blockBase
  have hShift : Continuous (fun s : ℝ => s - 1) := continuous_id.sub continuous_const
  refine Continuous.if_le ((continuous_const.sub hx).add hz)
    ((continuous_const.sub (hz.comp hShift)).add (hy.comp hShift)) continuous_id continuous_const ?_
  intro s hs
  change s = 1 at hs
  subst s
  simp [hz₀, hy₀]

theorem blockBase_bound (before bridge after : ℝ → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hBefore : ∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K)
    (hBridge : ∀ s ∈ Icc (0 : ℝ) 1, |bridge s| ≤ K)
    (hAfter : ∀ s ∈ Icc (0 : ℝ) 1, |after s| ≤ K)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : |blockBase before bridge after s| ≤ 3 * K := by
  unfold blockBase
  have habs (x y z : ℝ) : |x - y + z| ≤ |x| + |y| + |z| := by
    refine (abs_add_le (x - y) z).trans ?_
    have hd : |x - y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
    exact add_le_add hd le_rfl
  split
  · rename_i h
    refine (habs _ _ _).trans ?_
    linarith [hBefore 1 (by norm_num), hBefore s ⟨hs.1, h⟩, hBridge s ⟨hs.1, h⟩]
  · rename_i h
    have hs' : s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [lt_of_not_ge h], by linarith [hs.2]⟩
    refine (habs _ _ _).trans ?_
    linarith [hBridge 1 (by norm_num), hBridge _ hs', hAfter _ hs']

private theorem gaussian_lower_on_rails (V : ℝ≥0) (hV : 0 < V) (H : ℝ) :
    ∀ x ∈ Icc (leftRail H) (rightRail H), ∀ y ∈ Icc (leftRail H) (rightRail H),
      x ≤ y → gaussianPDFReal 0 V (railBound H) * (y - x) ≤ (gaussianReal 0 V).real (Ioc x y) := by
  intro x hx y hy hxy
  let c := gaussianPDFReal 0 V (railBound H)
  have hle (z : ℝ) (hz : z ∈ Ioc x y) : c ≤ gaussianPDFReal 0 V z := by
    have hBound : |z| ≤ railBound H := rail_abs H z ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩
    have hS : z ^ 2 ≤ railBound H ^ 2 := by
      rw [← sq_abs z]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hBound)).2 hBound
    dsimp [c]
    simp only [gaussianPDFReal_def, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hDen : (0 : ℝ) ≤ 2 * (V : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (neg_le_neg hS) hDen
  have hInt : (∫ _ in Ioc x y, c) ≤ ∫ z in Ioc x y, gaussianPDFReal 0 V z :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc hle
  rw [Measure.real_def, gaussianReal_apply_eq_integral _ hV.ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  convert hInt using 1
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  ring

/-- The common mass interval for normalized two-block Brownian windows, uniformly
over bounded endpoint and bridge profiles. -/
theorem gaussian_block_minorization (V : ℝ≥0) (hV : 0 < V) (K : ℝ) (hK : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (before bridge after : ℝ → ℝ),
      Continuous before → Continuous bridge → Continuous after → bridge 0 = 0 → after 0 = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K) →
      (∀ s ∈ Icc (0 : ℝ) 1, |bridge s| ≤ K) →
      (∀ s ∈ Icc (0 : ℝ) 1, |after s| ≤ K) →
      ∀ a ∈ Icc (1 : ℝ) 2, ∀ b ∈ Icc (1 : ℝ) 2, a ≤ b →
        η * (b - a) ≤ (gaussianReal 0 V).real (blockMass before bridge after ⁻¹' Ioc a b) := by
  let H := 3 * K
  let δ := gaussianPDFReal 0 V (railBound H)
  have hδ : 0 < δ := gaussianPDFReal_pos _ _ _ hV.ne'
  have hLip : 0 < roofLipschitz H := by unfold roofLipschitz; positivity
  refine ⟨δ / roofLipschitz H, div_pos hδ hLip, ?_⟩
  intro before bridge after hc₁ hc₂ hc₃ hz₀ hy₀ h₁ h₂ h₃ a ha b hb hab
  have hCont := continuous_blockBase before bridge after hc₁ hc₂ hc₃ hz₀ hy₀
  have hm := roof_interval_minorization (gaussianReal 0 V) (blockBase before bridge after) hCont H δ
    (by dsimp [H]; positivity) hδ.le (blockBase_bound before bridge after K hK h₁ h₂ h₃)
    (gaussian_lower_on_rails V hV H) a ha b hb hab
  have hEq : blockMass before bridge after = roof (blockBase before bridge after) :=
    funext (block_mass_eq_roof before bridge after hz₀)
  rw [hEq]
  exact hm

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem regenerated_measurable (R : Ω → ℝ) (hR : Measurable R) (c : ℝ) :
    MeasurableSet (regenerated R c) := hR measurableSet_Iic

private theorem profile_integral_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (f : ℝ → ℝ) (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : ℝ) (hLimit : Tendsto f atTop (𝓝 p)) :
    Tendsto (fun c => ∫ ω, restartedProfile f R c ω ∂μ) atTop (𝓝 (μ.real univ * p)) := by
  have hm (c : ℝ) : Measurable (restartedProfile f R c) :=
    (hf.comp (measurable_const.sub hR)).indicator (regenerated_measurable R hR c)
  have hNorm (c : ℝ) (ω : Ω) : ‖restartedProfile f R c ω‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs]
    by_cases h : ω ∈ regenerated R c
    · unfold restartedProfile
      rw [indicator_of_mem h, abs_of_nonneg (hBound _).1]
      exact (hBound _).2
    · simp [restartedProfile, indicator_of_notMem h]
  have hConv (ω : Ω) : Tendsto (fun c => restartedProfile f R c ω) atTop (𝓝 p) := by
    have hShift : Tendsto (fun c : ℝ => c - R ω) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-R ω) tendsto_id
    refine (hLimit.comp hShift).congr' ?_
    filter_upwards [eventually_ge_atTop (R ω)] with c hc
    exact (indicator_of_mem hc _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun c ω => restartedProfile f R c ω) (f := fun _ => p) (fun _ => 1)
    (Eventually.of_forall fun c => (hm c).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall (hNorm c)) (integrable_const _)
    (Eventually.of_forall hConv)
  simpa only [integral_const, smul_eq_mul] using h

theorem before_regeneration_probability_vanishes (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) :
    Tendsto (fun c => μ.real (regenerated R c)ᶜ) atTop (𝓝 0) := by
  let g := fun c : ℝ => (regenerated R c)ᶜ.indicator (fun _ : Ω => (1 : ℝ))
  have hm (c : ℝ) : MeasurableSet (regenerated R c)ᶜ := (regenerated_measurable R hR c).compl
  have hNorm (c : ℝ) (ω : Ω) : ‖g c ω‖ ≤ (1 : ℝ) := by
    by_cases h : ω ∈ (regenerated R c)ᶜ <;> simp [g, h]
  have hConv (ω : Ω) : Tendsto (fun c => g c ω) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (R ω)] with c hc
    have h : ω ∈ regenerated R c := hc
    simp [g, h]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := g) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun c => (measurable_const.indicator (hm c)).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall (hNorm c)) (integrable_const _)
    (Eventually.of_forall hConv)
  have hEq : (fun c => ∫ ω, g c ω ∂μ) = fun c => μ.real (regenerated R c)ᶜ := by
    funext c
    exact integral_indicator_one (hm c)
  rw [hEq] at h
  simpa only [integral_zero] using h

private theorem event_limit_after_restart (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (f : ℝ → ℝ) (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : ℝ) (hLimit : Tendsto f atTop (𝓝 p))
    (S : Set Ω) (event : ℝ → Set Ω)
    (hRestart : ∀ c, μ.real (event c ∩ regenerated R c) = ∫ ω in S, restartedProfile f R c ω ∂μ) :
    Tendsto (fun c => μ.real (event c)) atTop (𝓝 (μ.real S * p)) := by
  have hLow : Tendsto (fun c => μ.real (event c ∩ regenerated R c)) atTop (𝓝 (μ.real S * p)) := by
    simp_rw [hRestart]
    simpa only [measureReal_restrict_apply_univ] using
      profile_integral_limit (μ.restrict S) R hR f hf hBound p hLimit
  have hUpper := hLow.add (before_regeneration_probability_vanishes μ R hR)
  rw [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLow hUpper
    (fun c => measureReal_mono inter_subset_left (measure_ne_top _ _)) ?_
  intro c
  have hsub : event c ⊆ (event c ∩ regenerated R c) ∪ (regenerated R c)ᶜ := by
    intro ω hω
    by_cases h : ω ∈ regenerated R c
    · exact .inl ⟨hω, h⟩
    · exact .inr h
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- A bounded renewal profile with a level limit decorrelates from all earlier events
that can be tested at the regeneration cut. -/
theorem restarted_events_decorrelate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (f : ℝ → ℝ) (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : ℝ) (hLimit : Tendsto f atTop (𝓝 p))
    (A : Set Ω) (B : ℝ → Set Ω)
    (hRestartB : ∀ c, μ.real (B c ∩ regenerated R c) = ∫ ω, restartedProfile f R c ω ∂μ)
    (hRestartAB : ∀ c, μ.real ((A ∩ B c) ∩ regenerated R c) = ∫ ω in A, restartedProfile f R c ω ∂μ) :
    Tendsto (fun c => |μ.real (A ∩ B c) - μ.real A * μ.real (B c)|) atTop (𝓝 0) := by
  have hB : Tendsto (fun c => μ.real (B c)) atTop (𝓝 p) := by
    have h := event_limit_after_restart μ R hR f hf hBound p hLimit univ B
      (fun c => by rw [Measure.restrict_univ]; exact hRestartB c)
    simpa only [probReal_univ, one_mul] using h
  have hA := event_limit_after_restart μ R hR f hf hBound p hLimit A (fun c => A ∩ B c) hRestartAB
  have h := (hA.sub (hB.const_mul (μ.real A))).abs
  simpa only [sub_self, abs_zero] using h

/-- A short physical gap implies a large amount of mass in one fixed random window. -/
theorem large_level_short_physical_gap (μ : Measure Ω) [IsFiniteMeasure μ]
    (clock inverse : Ω → ℝ → ℝ) (b L : ℝ)
    (hMono : ∀ ω, StrictMono (clock ω)) (hInverse : ∀ ω c, clock ω (inverse ω c) = c)
    (hMass : Measurable (fun ω => clock ω (inverse ω b + L) - b)) :
    Tendsto (fun c => μ.real {ω | inverse ω c ≤ inverse ω b + L}) atTop (𝓝 0) := by
  let R := fun ω => clock ω (inverse ω b + L) - b
  have hShift : Tendsto (fun c : ℝ => c - b - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, add_assoc, id_eq] using
      tendsto_atTop_add_const_right atTop (-b + -1) tendsto_id
  have hBad := (before_regeneration_probability_vanishes μ R hMass).comp hShift
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ hBad
  intro c
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  have hraw := (hMono ω).monotone h
  rw [hInverse ω c] at hraw
  change ¬R ω ≤ c - b - 1
  dsimp [R]
  linarith

end

end BrownianClock

theorem OMA.solution : type_of% @OMA.S_mo_361618.main := by
  refine ⟨BrownianClock.block_mass_eq_roof, fun V hV K hK => BrownianClock.gaussian_block_minorization V hV K hK,
    ?_, ?_⟩
  · intro Ω _ μ _ clock inverse b L hMono hInverse hMass
    exact BrownianClock.large_level_short_physical_gap μ clock inverse b L hMono hInverse hMass
  · intro Ω _ μ _ R hR f hf hBound p hLimit A B hB hAB
    exact BrownianClock.restarted_events_decorrelate μ R hR f hf hBound p hLimit A B hB hAB
