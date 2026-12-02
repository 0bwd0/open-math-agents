import OMAStatements.S_mo_223492
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.mo223492_aux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (x : ℝ) (hx : 0 ≤ x) (h : P.map Y = gaussianReal 0 x.toNNReal) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂P = ENNReal.ofReal (Real.exp (x / 2)) := by
  have hm := mgf_gaussianReal h 1
  have hint : Integrable (fun ω => Real.exp (1 * Y ω)) P := by
    rw [← mgf_pos_iff, hm]; exact Real.exp_pos _
  simp only [one_mul] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  have : mgf Y P 1 = ∫ ω, Real.exp (Y ω) ∂P := by simp [mgf]
  rw [← this, hm, Real.coe_toNNReal _ hx]; ring_nf

open MeasureTheory ProbabilityTheory OMA.S_mo_223492 in
theorem OMA.solution : type_of% @OMA.S_mo_223492.main := by
  intro Ω _ P _ W X hW hX hpaths hlaw
  rintro ⟨R, hR, hRel⟩
  let F : NNReal → MeasurableSpace Ω :=
    fun t => ⨆ s : Set.Iic t, MeasurableSpace.comap (X s.1) (borel ℝ)
  have hFle : ∀ t, F t ≤ ‹MeasurableSpace Ω› := fun t => iSup_le fun s => (hX s.1).comap_le
  have hmono : F 1 ≤ F 2 := iSup_le fun s =>
    le_iSup_of_le (⟨s.1, Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp s.2) one_le_two)⟩ :
      Set.Iic (2 : NNReal)) le_rfl
  have hX1F : Measurable[F 1] (X 1) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le (⟨1, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic (1 : NNReal)) le_rfl)
  let Z : NNReal → Ω → ENNReal := fun t ω =>
    ENNReal.ofReal (Real.exp (1 * X t ω - 1 ^ 2 * (1 - Real.exp (-2 * (t : ℝ))) / 4))
  have hZm : ∀ t, Measurable (Z t) := fun t =>
    (Real.measurable_exp.comp (((hX t).const_mul 1).sub_const _)).ennreal_ofReal
  have hagree : ∀ A, MeasurableSet[F 1] A → ∫⁻ ω in A, Z 2 ω ∂P = ∫⁻ ω in A, Z 1 ω ∂P := by
    intro A hA
    rw [← hRel 1 2 (by norm_num) A (hmono _ hA), ← hRel 1 1 (by norm_num) A hA]
  have htrim : (P.withDensity (Z 2)).trim (hFle 1) = (P.withDensity (Z 1)).trim (hFle 1) := by
    refine @Measure.ext _ (F 1) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA,
      withDensity_apply _ (hFle 1 A hA), withDensity_apply _ (hFle 1 A hA)]
    exact hagree A hA
  let g : Ω → ENNReal := fun ω => ENNReal.ofReal (Real.exp (X 1 ω))
  have hgF : Measurable[F 1] g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hX1F)
  have hgm : Measurable g := hgF.mono (hFle 1) le_rfl
  have hmain : ∫⁻ ω, (Z 2 * g) ω ∂P = ∫⁻ ω, (Z 1 * g) ω ∂P := by
    rw [← lintegral_withDensity_eq_lintegral_mul P (hZm 2) hgm,
      ← lintegral_withDensity_eq_lintegral_mul P (hZm 1) hgm,
      ← lintegral_trim (hFle 1) hgF, ← lintegral_trim (hFle 1) hgF, htrim]
  have L12 := hlaw 2 ![1, 2] 0 ![1, 1]
  have L11 := hlaw 2 ![1, 1] 0 ![1, 1]
  have L2 := hlaw 1 ![2] 0 ![1]
  have L1 := hlaw 1 ![1] 0 ![1]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, zero_mul, zero_add, one_mul] at L12 L11 L2 L1
  set k11 := kernelInner 1 1 0 1 0 1 with hk11def
  set k12 := kernelInner 1 2 0 1 0 1 with hk12def
  set k21 := kernelInner 2 1 0 1 0 1 with hk21def
  set k22 := kernelInner 2 2 0 1 0 1 with hk22def
  have hk11pos : 0 < k11 := by
    rw [hk11def]; unfold kernelInner
    simp only [NNReal.coe_one, min_self, zero_add, one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (by fun_prop : Continuous fun u : ℝ => Real.exp (u - 1) * Real.exp (u - 1)).intervalIntegrable _ _
    · intro u _; positivity
    · norm_num
  have hk22 : 0 ≤ k22 := by
    rw [hk22def]; unfold kernelInner
    simp only [NNReal.coe_ofNat, min_self, zero_add, one_mul]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u _; positivity
  have hk12 : k12 = Real.exp (-1) * k11 := by
    rw [hk12def, hk11def]; unfold kernelInner
    simp only [NNReal.coe_one, NNReal.coe_ofNat, zero_add, one_mul]
    rw [show min (1:ℝ) 2 = 1 by norm_num, min_self, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hk21 : k21 = Real.exp (-1) * k11 := by
    rw [hk21def, hk11def]; unfold kernelInner
    simp only [NNReal.coe_one, NNReal.coe_ofNat, zero_add, one_mul]
    rw [show min (2:ℝ) 1 = 1 by norm_num, min_self, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have I11 := OMA.mo223492_aux P _ _ (by positivity) L11
  have I12 := OMA.mo223492_aux P _ _ (by rw [hk12, hk21]; positivity) L12
  have I2 := OMA.mo223492_aux P _ _ hk22 L2
  have I1 := OMA.mo223492_aux P _ _ hk11pos.le L1
  have ez : ∀ (t : NNReal) (f : Ω → ℝ) (ω : Ω), Z t ω * ENNReal.ofReal (Real.exp (f ω)) =
      ENNReal.ofReal (Real.exp (-(1 ^ 2 * (1 - Real.exp (-2 * (t : ℝ))) / 4))) *
        ENNReal.ofReal (Real.exp (f ω + X t ω)) := by
    intro t f ω
    simp only [Z]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have ez1 : ∀ (t : NNReal) (ω : Ω), Z t ω =
      ENNReal.ofReal (Real.exp (-(1 ^ 2 * (1 - Real.exp (-2 * (t : ℝ))) / 4))) *
        ENNReal.ofReal (Real.exp (X t ω)) := by
    intro t ω
    simp only [Z]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hm2 : ∫⁻ ω, (Z 2 * g) ω ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-(1 ^ 2 * (1 - Real.exp (-2 * ((2 : NNReal) : ℝ))) / 4))) *
        ENNReal.ofReal (Real.exp (X 1 ω + X 2 ω)) ∂P :=
    lintegral_congr fun ω => ez 2 (X 1) ω
  have hm1 : ∫⁻ ω, (Z 1 * g) ω ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-(1 ^ 2 * (1 - Real.exp (-2 * ((1 : NNReal) : ℝ))) / 4))) *
        ENNReal.ofReal (Real.exp (X 1 ω + X 1 ω)) ∂P :=
    lintegral_congr fun ω => ez 1 (X 1) ω
  rw [hm2, hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, I12, I11,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add,
    ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp] at hmain
  have hU : ∀ t : NNReal, 0 < t → ∀ v : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X t ω)) ∂P = ENNReal.ofReal (Real.exp (v / 2)) →
      -(1 ^ 2 * (1 - Real.exp (-2 * (t : ℝ))) / 4) + v / 2 = 0 := by
    intro t ht v hv
    have h := hRel 1 t ht Set.univ MeasurableSet.univ
    rw [measure_univ, Measure.restrict_univ] at h
    change (1 : ENNReal) = ∫⁻ ω, Z t ω ∂P at h
    rw [lintegral_congr (ez1 t), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hv,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff zero_le_one (Real.exp_pos _).le, eq_comm,
      Real.exp_eq_one_iff] at h
    exact h
  have hU2 := hU 2 (by norm_num) _ I2
  have hU1 := hU 1 (by norm_num) _ I1
  have hlt : Real.exp (-1) * k11 < 1 * k11 :=
    mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr (by norm_num)) hk11pos
  rw [hk12, hk21] at hmain
  linarith
