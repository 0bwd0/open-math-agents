import OMAStatements.S_mo_221017
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_221017
private def line (g : ℝ → ℝ) (p : ℝ) := (1-p)*g 0 + p*g 1
private lemma line_cont (g : ℝ → ℝ) : Continuous (line g) := by unfold line; fun_prop
private lemma mix_int (p : ℝ) (g : ℝ → ℝ) : Integrable g (mix p) := by
  apply Integrable.add_measure <;> exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
private lemma mix_val {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (g : ℝ → ℝ) :
    (∫ x, g x ∂mix p) = line g p := by
  have hi := (integrable_add_measure.mp (mix_int p g))
  rw [mix, integral_add_measure hi.1 hi.2]
  simp [integral_smul_measure, line, ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
private lemma mean_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) : Integrable (fun x : ℝ => x) μ ∧ (∫ x, x ∂μ) ∈ Icc (0:ℝ) 1 := by
  have hi : Integrable (fun x : ℝ => x) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) aestronglyMeasurable_id
    filter_upwards [hs] with x hx using (by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  refine ⟨hi, integral_nonneg_of_ae (hs.mono fun x hx => hx.1), ?_⟩
  simpa using integral_mono_ae hi (integrable_const (1:ℝ)) (hs.mono fun x hx => hx.2)
private lemma reduce {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    {g : ℝ → ℝ} (hc : ConcaveOn ℝ (Icc 0 1) g) (hg : Integrable g μ) : line g (∫ x, x ∂μ) ≤ ∫ x, g x ∂μ := by
  have hi := (mean_aux hs).1
  have hj : Integrable (fun x : ℝ => 1-x) μ := (integrable_const 1).sub hi
  have hle : ∀ᵐ x ∂μ, line g x ≤ g x := by
    filter_upwards [hs] with x hx
    have hh := hc.2 (show (0:ℝ) ∈ Icc 0 1 by simp) (show (1:ℝ) ∈ Icc 0 1 by simp) (sub_nonneg.mpr hx.2) hx.1 (show 1-x+x=1 by ring)
    simpa [line, smul_eq_mul] using hh
  have he := integral_mono_ae ((hj.mul_const (g 0)).add (hi.mul_const (g 1))) hg hle
  simpa [line, integral_add (hj.mul_const (g 0)) (hi.mul_const (g 1)), integral_mul_const, integral_sub (integrable_const 1) hi] using he

theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro k c f hf hc hne
  let S := Icc (0:ℝ) 1 ∩ ⋂ i, {p | line (c i) p ≤ 0}
  have hm : ∀ μ, feasible c f μ → (∫ x, x ∂μ) ∈ S := by
    rintro μ ⟨hμ, hs, _, h⟩
    exact ⟨(mean_aux hs).2, mem_iInter.mpr fun i => (reduce hs (hc i) (h i).1).trans (h i).2⟩
  obtain ⟨ν,hν⟩ := hne
  have hcomp : IsCompact S := isCompact_Icc.inter_right (isClosed_iInter fun i => isClosed_le (line_cont (c i)) continuous_const)
  obtain ⟨p,hp,hmin⟩ := hcomp.exists_isMinOn ⟨_,hm ν hν⟩ (line_cont f).continuousOn
  refine ⟨p,hp.1, ⟨⟨?_⟩, ?_, mix_int p f, fun i => ⟨mix_int p _, ?_⟩⟩, ?_⟩
  · simp [mix, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.1.2) hp.1.1]
  · rw [mix, ae_add_measure_iff]
    constructor <;> apply Measure.smul_absolutelyContinuous.ae_le <;> apply (ae_dirac_iff (p := fun x : ℝ => x ∈ Icc 0 1) measurableSet_Icc).2 <;> simp
  · rw [mix_val hp.1]; exact mem_iInter.mp hp.2 i
  · rintro μ hh
    have := hh.1
    rw [mix_val hp.1]
    exact (hmin (hm μ hh)).trans (reduce hh.2.1 hf hh.2.2.1)
