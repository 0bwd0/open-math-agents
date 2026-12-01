import OMAStatements.S_mo_237367
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_237367
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let f : ℝ → ℝ≥0 := fun u => Real.toNNReal (-Real.log u)
  have hf : Measurable f := by dsimp [f]; fun_prop
  let ν := μ.map f
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  have htail (a : ℝ≥0) : ν (Ioi a) = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
    change μ.map f (Ioi a) = _
    rw [Measure.map_apply hf measurableSet_Ioi, Measure.restrict_apply (measurableSet_Ioi.preimage hf)]
    have he : f ⁻¹' Ioi a ∩ Ioc 0 1 = Ioo 0 (Real.exp (-(a : ℝ))) := by
      ext u
      change (a < (-Real.log u).toNNReal ∧ 0 < u ∧ u ≤ 1) ↔ 0 < u ∧ u < Real.exp (-(a : ℝ))
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal', lt_max_iff]
      constructor
      · rintro ⟨h, hu, -⟩
        refine ⟨hu, (Real.log_lt_iff_lt_exp hu).mp ?_⟩
        rcases h with h | h <;> linarith [a.property]
      · rintro ⟨hu, h⟩
        have hh := (Real.log_lt_iff_lt_exp hu).mpr h
        refine ⟨Or.inl (by linarith), hu, h.le.trans ?_⟩
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.property)
    rw [he, Real.volume_Ioo, sub_zero]
  refine ⟨ν, inferInstance, ?_⟩
  intro Ω S mΩ mS P hP X hX θ
  refine ⟨Prod.snd, measurable_snd, ?_, ?_, fun _ _ => rfl⟩
  · intro x a
    have he : {p : Ω × ℝ≥0 | a < p.2} = univ ×ˢ Ioi a := by ext; simp
    rw [he, Measure.prod_prod, measure_univ, one_mul, htail]
  · intro x
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B hA hB
    let F := fun w : Ω => fun t => X t w
    have hF : Measurable F := measurable_pi_lambda _ hX
    have hi : (fun p : Ω × ℝ≥0 => F p.1) ⁻¹' A ∩ Prod.snd ⁻¹' B = (F ⁻¹' A) ×ˢ B := rfl
    change ((P x).prod ν) ((fun p : Ω × ℝ≥0 => F p.1) ⁻¹' A ∩ Prod.snd ⁻¹' B) = _
    rw [hi, Measure.prod_prod]
    have ha : (fun p : Ω × ℝ≥0 => F p.1) ⁻¹' A = (F ⁻¹' A) ×ˢ univ := by ext; simp
    have hb : (Prod.snd : Ω × ℝ≥0 → _) ⁻¹' B = univ ×ˢ B := by ext; simp
    change _ = ((P x).prod ν) ((fun p : Ω × ℝ≥0 => F p.1) ⁻¹' A) * ((P x).prod ν) (Prod.snd ⁻¹' B)
    rw [ha, hb, Measure.prod_prod, Measure.prod_prod]
    simp
