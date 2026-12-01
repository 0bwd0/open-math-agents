import OMAStatements.S_mo_100739
import Mathlib
open OMA.S_mo_100739 MeasureTheory Set
open scoped ENNReal
private theorem cm : Continuous curve := by unfold curve; fun_prop
private theorem compactS : IsCompact sums := by
  apply IsCompact.image (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  unfold curve
  fun_prop
private def boxR (r : ℝ) (n : ℕ) : Set Plane := Icc 0 (n*r) ×ˢ Icc 0 (n*r^4)
private theorem bm (r : ℝ) (n : ℕ) : MeasurableSet (boxR r n) := measurableSet_Icc.prod measurableSet_Icc
private theorem lowerA (r : ℝ) (_hr : 0 < r) (hu : r ≤ 1) : ENNReal.ofReal r ≤ arc (boxR r 1) := by
  rw [arc, Measure.map_apply cm.measurable (bm ..), withDensity_apply _ ((bm ..).preimage cm.measurable)]
  calc
    ENNReal.ofReal r = ∫⁻ t in Icc 0 r, (1 : ℝ≥0∞) ∂(volume.restrict (Icc (-1 : ℝ) 1)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc (by norm_num) hu), Real.volume_Icc, sub_zero]
    _ ≤ _ := by
      apply lintegral_mono' (Measure.restrict_mono_set _ ?_)
      · intro t
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (4*t^3)])
      · intro t ht
        change t ∈ Icc 0 ((1:ℕ)*r) ∧ t^4 ∈ Icc 0 ((1:ℕ)*r^4)
        simpa using And.intro ht (And.intro (by positivity : 0 ≤ t^4) (pow_le_pow_left₀ ht.1 ht.2 4))
private theorem convBound (μ ν : Measure Plane) [SFinite ν] (r : ℝ) (n m : ℕ) : μ (boxR r n) * ν (boxR r m) ≤ μ.conv ν (boxR r (n+m)) := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) (bm ..), ← Measure.prod_prod]
  apply measure_mono
  intro p hp
  obtain ⟨⟨⟨h1,h2⟩,h3,h4⟩,⟨h5,h6⟩,h7,h8⟩ := hp
  change (0 ≤ p.1.1 + p.2.1 ∧ _ ≤ _) ∧ (0 ≤ p.1.2 + p.2.2 ∧ _ ≤ _)
  simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, add_mul]
  exact ⟨⟨add_nonneg h1 h5,add_le_add h2 h6⟩, add_nonneg h3 h7, add_le_add h4 h8⟩

theorem OMA.solution : type_of% @OMA.S_mo_100739.main := by
  rintro ⟨f,hf,he⟩
  obtain ⟨C,hC⟩ := compactS.bddAbove_image hf
  have hupp (r : ℝ) (hr : 0 < r) : (arc.conv arc).conv arc (boxR r 3) ≤ ENNReal.ofReal C * ENNReal.ofReal (9*r^5) := by
    rw [he, withDensity_apply _ (bm ..), Measure.restrict_restrict (bm ..)]
    calc
      _ ≤ ∫⁻ x in boxR r 3 ∩ sums, ENNReal.ofReal C ∂volume := by
        apply setLIntegral_mono measurable_const
        intro x hx
        exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem f hx.2))
      _ ≤ ENNReal.ofReal C * volume (boxR r 3) := by
        rw [lintegral_const, Measure.restrict_apply_univ]; exact mul_le_mul' le_rfl (measure_mono inter_subset_left)
      _ = _ := by
        rw [boxR, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 2 <;> norm_num <;> ring
  let r := 1 / (10*(|C|+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith [abs_nonneg C]
  have ha := lowerA r hr hr1
  let : SFinite arc := by unfold arc; infer_instance
  have h : ENNReal.ofReal r * ENNReal.ofReal r * ENNReal.ofReal r ≤ ENNReal.ofReal C * ENNReal.ofReal (9*r^5) := calc
    _ ≤ (arc.conv arc) (boxR r 2) * arc (boxR r 1) := mul_le_mul' ((mul_le_mul' ha ha).trans (convBound arc arc r 1 1)) ha
    _ ≤ _ := (convBound (arc.conv arc) arc r 2 1).trans (hupp r hr)
  rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)] at h
  have hC0 : 0 ≤ |C| := abs_nonneg _
  have h' := h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self C)) _)
  rw [← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  have heq : r * (10*(|C|+1)) = 1 := by dsimp [r]; field_simp
  have small : 9 * |C| * r^2 < 1 := by nlinarith [mul_nonneg hC0 (mul_nonneg hr.le (sub_nonneg.mpr hr1)),mul_nonneg hC0 hr.le]
  nlinarith [mul_pos (sub_pos.mpr small) (pow_pos hr 3)]
