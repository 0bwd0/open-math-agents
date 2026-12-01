import OMAStatements.S_mo_180160
import Mathlib
open OMA.S_mo_180160 MeasureTheory Filter
private theorem plen {n i : ℕ} (v : Fin i → Fin n) (j : Fin i) : (edgeLabel v j).length = j.val + 1 := by
  simp [edgeLabel]
theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  classical
  intro Ω m μ hm n p edge he hi i c hc
  have ha (v : Fin i → Fin n) : MeasurableSet (alive edge v) := (path v).measurableSet_biInter fun l _ => he l
  have hprob (v : Fin i → Fin n) : μ.real (alive edge v) = p.val ^ i := by
    have hinj : Function.Injective (edgeLabel v) := by
      intro j k h
      have := congrArg List.length h
      simp only [plen] at this
      apply Fin.ext
      omega
    have hem : [] ∉ path v := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have := plen v j
      rw [hj] at this
      simp at this
    rw [alive, hi _ hem]
    simp [path, Finset.card_image_of_injective _ hinj]
  have hint (v : Fin i → Fin n) : Integrable ((alive edge v).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (ha v)
  have hgen : Integrable (generation edge i) μ := integrable_finsetSum _ fun v _ => hint v
  have hmean : ∫ ω, generation edge i ω ∂μ = ((n : ℝ) * p.val)^i := by
    simp only [generation, integral_finsetSum _ (fun v _ => hint v), integral_indicator_const _ (ha _), hprob, smul_eq_mul, mul_one]
    simp [mul_pow]
  have hnn : 0 ≤ᵐ[μ] generation edge i := Eventually.of_forall fun ω => Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hc' : 0 < c := by linarith
  let M := ((n : ℝ) * p.val)^i
  have hM : 0 ≤ M := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) p.property.1) _
  by_cases hz : M = 0
  · change μ.real {ω | c * M < generation edge i ω} ≤ 1 / c
    rw [hz, mul_zero]
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hgen).mp (hmean.trans hz)
    have hn : ∀ᵐ ω ∂μ, ¬ (0 < generation edge i ω) := by
      filter_upwards [hzero] with ω h
      simp [h]
    have hs : μ {ω | 0 < generation edge i ω} = 0 := by simpa using ae_iff.mp hn
    rw [measureReal_def, hs]
    simp [le_of_lt hc']
  · have hpos := lt_of_le_of_ne hM (Ne.symm hz)
    have h := mul_meas_ge_le_integral_of_nonneg hnn hgen (c * M)
    rw [hmean] at h
    change _ ≤ M at h
    have hsub : μ.real {ω | c * M < generation edge i ω} ≤ μ.real {ω | c * M ≤ generation edge i ω} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hw
      change c * M < generation edge i ω at hw
      exact hw.le
    change μ.real {ω | c * M < generation edge i ω} ≤ 1 / c
    apply (le_div_iff₀ hc').2
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      _ = (c * M) * μ.real {ω | c * M < generation edge i ω} := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsub (mul_nonneg hc'.le hM)
      _ ≤ 1 * M := by simpa using h
