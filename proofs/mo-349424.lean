import OMAStatements.S_mo_349424
import Mathlib

open MeasureTheory OMA.S_mo_349424

noncomputable def aa : Fin 2 → ℂ := ![1, -1]

noncomputable def gg (δ : ℝ) (x : ℝ) : ℝ :=
  ‖(δ : ℂ) * ((if x ≤ 0 ∧ 0 ≤ x + (2 * δ)⁻¹ then (1 : ℂ) else 0) +
    (if x ≤ 1 ∧ 1 ≤ x + (2 * δ)⁻¹ then (-1 : ℂ) else 0))‖ ^ 2

lemma short_eq (δ : ℝ) : shortMean 2 aa δ = ∫ x, gg δ x := by
  unfold shortMean gg
  congr 1
  funext x
  simp [Fin.sum_univ_two, aa]

lemma gg_le (δ x : ℝ) : gg δ x ≤ 4 * δ ^ 2 := by
  unfold gg
  have hd : ‖(δ : ℂ)‖ ^ 2 = δ ^ 2 := by simp
  split_ifs <;> simp [norm_mul, mul_pow, hd] <;> nlinarith [sq_nonneg δ]

lemma gg_zero (δ x : ℝ) (hδ : 0 < δ) (hx : x ∉ Set.Icc (-(2 * δ)⁻¹) 1) : gg δ x = 0 := by
  unfold gg
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.2])]; simp
  · rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.1])]; simp

lemma gg_mid (δ x : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    gg δ x = δ ^ 2 := by
  unfold gg
  have hL : 1 ≤ (2 * δ)⁻¹ := by
    rw [le_inv_comm₀ one_pos (by positivity)]; linarith
  rw [if_neg (by intro h; linarith [h.1, hx.1]), if_pos ⟨hx.2, by linarith [hx.1]⟩]
  simp

lemma gg_meas (δ : ℝ) : Measurable (gg δ) := by
  unfold gg
  have m1 : Measurable fun x : ℝ => if x ≤ 0 ∧ 0 ≤ x + (2 * δ)⁻¹ then (1 : ℂ) else 0 :=
    Measurable.ite ((measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const _))) measurable_const
      measurable_const
  have m2 : Measurable fun x : ℝ => if x ≤ 1 ∧ 1 ≤ x + (2 * δ)⁻¹ then (-1 : ℂ) else 0 :=
    Measurable.ite ((measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const _))) measurable_const
      measurable_const
  exact ((measurable_const.mul (m1.add m2)).norm).pow_const 2

lemma gg_int (δ : ℝ) (hδ : 0 < δ) : Integrable (gg δ) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := Set.Icc (-(2 * δ)⁻¹) 1)]
  · apply Measure.integrableOn_of_bounded (M := 4 * δ ^ 2) (by simp)
      (gg_meas δ).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    have h0 : 0 ≤ gg δ x := by unfold gg; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact gg_le δ x
  · intro x hx
    by_contra h
    exact hx (gg_zero δ x hδ h)

lemma short_ge (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : δ ^ 2 ≤ shortMean 2 aa δ := by
  rw [short_eq]
  have h1 : ∫ x, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => δ ^ 2) x = δ ^ 2 := by
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp
  rw [← h1]
  apply integral_mono_of_nonneg
  · apply Filter.Eventually.of_forall
    intro x
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) x
  · exact gg_int δ hδ
  · apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, gg_mid δ x hδ hδ2 hx]
    · rw [Set.indicator_of_notMem hx]
      unfold gg; positivity

lemma arc_le (δ : ℝ) (hδ : 0 < δ) : arcMean 2 aa δ ≤ (2 * Real.pi * δ) ^ 2 * (2 * δ) := by
  unfold arcMean
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
    (C := (2 * Real.pi * δ) ^ 2)
    (f := fun θ => ‖∑ n : Fin 2, aa n *
      Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * θ))‖ ^ 2) (by
      intro θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθ' : |θ| ≤ δ := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      simp only [Fin.sum_univ_two, aa]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, Matrix.cons_val_zero, one_mul, Fin.val_one, Nat.cast_one, mul_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul]
      have key : ‖(1 : ℂ) + -Complex.exp (Complex.I * ↑(2 * Real.pi * θ))‖ ≤ 2 * Real.pi * δ := by
        rw [← norm_neg, neg_add, neg_neg, add_comm]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
        exact mul_le_mul_of_nonneg_left hθ' (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) key 2)
  refine this.trans (le_of_eq ?_)
  rw [abs_of_pos (by linarith)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_349424.main := by
  rintro ⟨C, hC, hbound⟩
  set δ : ℝ := 1 / (16 * Real.pi ^ 2 * (C + 1)) with hδd
  have hpi := Real.pi_pos
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδd, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three, sq_nonneg Real.pi]
  have h1 := short_ge δ hδ hδ2
  have h2 := hbound 2 aa δ hδ
  have h3 := arc_le δ hδ
  have h4 : δ ^ 2 ≤ C * ((2 * Real.pi * δ) ^ 2 * (2 * δ)) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC))
  have h5 : 1 ≤ C * (8 * Real.pi ^ 2 * δ) := by
    have : δ ^ 2 * 1 ≤ δ ^ 2 * (C * (8 * Real.pi ^ 2 * δ)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h6 : C * (8 * Real.pi ^ 2 * δ) < 1 := by
    rw [hδd]
    rw [show C * (8 * Real.pi ^ 2 * (1 / (16 * Real.pi ^ 2 * (C + 1)))) = C / (2 * (C + 1)) by
      field_simp; ring]
    rw [div_lt_one (by positivity)]
    linarith
  linarith
