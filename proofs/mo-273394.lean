import OMAStatements.S_mo_273394
import Mathlib

open OMA.S_mo_273394 MeasureTheory ProbabilityTheory

private lemma mu_pos_of_monotone
    {φ : ℝ → ℝ} (hmono : Monotone φ) (hne : ∃ a b : ℝ, φ a ≠ φ b)
    {β : ℝ} (hβ : 0 < β)
    (hint : Integrable (fun x : ℝ => x * φ (β * x)) (gaussianReal 0 1)) :
    0 < mu φ β := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hγ_neg : γ.map (fun x : ℝ => -x) = γ := by
    simp [γ, gaussianReal_map_neg]
  set f : ℝ → ℝ := fun x => x * φ (β * x)
  have hf_int_map : Integrable f (γ.map (fun x : ℝ => -x)) := by
    rwa [hγ_neg]
  have hf_neg_int : Integrable (fun x : ℝ => f (-x)) γ := by
    exact (integrable_map_measure hf_int_map.aestronglyMeasurable
      measurable_neg.aemeasurable).mp hf_int_map
  have h_eq_neg : ∫ x, f x ∂γ = ∫ x, f (-x) ∂γ := by
    conv_lhs => rw [← hγ_neg]
    exact integral_map measurable_neg.aemeasurable hf_int_map.aestronglyMeasurable
  set g : ℝ → ℝ := fun x => x * (φ (β * x) - φ (-(β * x)))
  have hg_eq : g = fun x => f x + f (-x) := by
    ext x
    simp only [g, f]
    ring_nf
  have hg_int : Integrable g γ := by
    rw [hg_eq]
    exact hint.add hf_neg_int
  have h_int_g : ∫ x, g x ∂γ = 2 * mu φ β := by
    rw [hg_eq, integral_add hint hf_neg_int, ← h_eq_neg]
    simp only [mu, f, γ]
    ring
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
    intro x
    simp only [g]
    rcases le_total 0 x with hx | hx
    · have hle : -(β * x) ≤ β * x := by nlinarith
      exact mul_nonneg hx (sub_nonneg.mpr (hmono hle))
    · have hle : β * x ≤ -(β * x) := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (hmono hle))
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, φ a < φ b := by
    rcases hne with ⟨a, b, hne'⟩
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  set M : ℝ := max |a| |b| + 1
  have hM_pos : 0 < M := by positivity
  set c : ℝ := M / β
  have hc_pos : 0 < c := div_pos hM_pos hβ
  set δ : ℝ := c * (φ b - φ a)
  have hδ_pos : 0 < δ := mul_pos hc_pos (sub_pos.mpr hab)
  set s : Set ℝ := Set.Ioi c
  have h_bound : ∀ x ∈ s, δ ≤ g x := by
    intro x hx
    have hcx : c < x := hx
    have hM_lt : M < β * x := by
      have := (div_lt_iff₀ hβ).mp hcx
      linarith
    have hb_le : b ≤ β * x := by
      have h1 : b ≤ |b| := le_abs_self b
      have h2 : |b| ≤ max |a| |b| := le_max_right _ _
      linarith
    have ha_ge : -(β * x) ≤ a := by
      have h1 : -|a| ≤ a := neg_abs_le a
      have h2 : |a| ≤ max |a| |b| := le_max_left _ _
      linarith
    have hφ_sub : φ b - φ a ≤ φ (β * x) - φ (-(β * x)) :=
      sub_le_sub (hmono hb_le) (hmono ha_ge)
    have hsub_pos : 0 < φ b - φ a := sub_pos.mpr hab
    simp only [g, δ]
    nlinarith
  have hγs_ne_zero : γ s ≠ 0 := by
    intro h0
    have hvol0 : volume s = 0 :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
    have hvol_top : volume s = ⊤ := Real.volume_Ioi
    rw [hvol_top] at hvol0
    exact ENNReal.top_ne_zero hvol0
  have hγs_pos : 0 < γ.real s :=
    ENNReal.toReal_pos hγs_ne_zero (measure_ne_top γ s)
  have h1 : γ.real s * δ ≤ ∫ x in s, g x ∂γ := by
    simpa [smul_eq_mul] using
      setIntegral_ge_of_const_le measurableSet_Ioi (measure_ne_top γ s) h_bound hg_int.integrableOn
  have h2 : ∫ x in s, g x ∂γ ≤ ∫ x, g x ∂γ :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nonneg)
  have hprod_pos : 0 < γ.real s * δ := mul_pos hγs_pos hδ_pos
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hmono hne β hβ hint
  rcases hmono with hmono | hanti
  · have hpos := mu_pos_of_monotone hmono hne hβ hint
    exact lt_of_lt_of_le hpos (le_abs_self _)
  · have hmono' : Monotone (fun x => -φ x) := hanti.neg
    have hne' : ∃ a b : ℝ, -φ a ≠ -φ b := by
      rcases hne with ⟨a, b, hab⟩
      exact ⟨a, b, fun h => hab (neg_inj.mp h)⟩
    have hint' : Integrable (fun x : ℝ => x * (-φ (β * x))) (gaussianReal 0 1) := by
      simpa [mul_neg] using hint.neg
    have hpos := mu_pos_of_monotone hmono' hne' hβ hint'
    have hmu_neg : mu (fun x => -φ x) β = -mu φ β := by
      simp only [mu, mul_neg, integral_neg]
    rw [hmu_neg] at hpos
    exact lt_of_lt_of_le hpos (neg_le_abs _)
