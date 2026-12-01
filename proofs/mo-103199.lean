import OMAStatements.S_mo_103199

open MeasureTheory Set
open scoped ENNReal

private noncomputable def mkDensity (c : ℝ) (hc : 0 < c) : OMA.S_mo_103199.Density :=
  ⟨(Ioc 0 c).indicator (fun _ => c⁻¹),
    ((integrableOn_const (C := c⁻¹) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn,
    Filter.Eventually.of_forall (fun x => indicator_nonneg (fun _ _ => inv_nonneg.mpr hc.le) x),
    by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr Ioc_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc.le, sub_zero,
        mul_inv_cancel₀ hc.ne']⟩

theorem OMA.solution : type_of% @OMA.S_mo_103199.main := by
  intro τ hτ
  let μ := volume.restrict (Ioi τ)
  have hsub : Ioi τ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hτ.le
  refine ⟨⟨fun f => (memLp_one_iff_integrable.mpr (f.2.1.mono_set hsub)).toLp f.val, ?_, ?_⟩, ?_⟩
  · intro f
    exact MemLp.coeFn_toLp _
  · intro f g
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hfg : ((((memLp_one_iff_integrable.mpr (f.2.1.mono_set hsub)).toLp f.val -
        (memLp_one_iff_integrable.mpr (g.2.1.mono_set hsub)).toLp g.val : Lp ℝ 1 μ) : ℝ → ℝ)) =ᵐ[μ]
        fun x => f.val x - g.val x := by
      filter_upwards [Lp.coeFn_sub
        ((memLp_one_iff_integrable.mpr (f.2.1.mono_set hsub)).toLp f.val)
        ((memLp_one_iff_integrable.mpr (g.2.1.mono_set hsub)).toLp g.val),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (f.2.1.mono_set hsub)),
        MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (g.2.1.mono_set hsub))] with x h1 h2 h3
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2, h3]
    filter_upwards [hfg] with x hx
    rw [hx, Real.norm_eq_abs]
  · refine ⟨mkDensity τ hτ, mkDensity (τ / 2) (half_pos hτ), ?_, ?_⟩
    · intro hae
      have hsub2 : Ioc (τ / 2) τ ⊆ Ioi (0 : ℝ) := fun _ hx => lt_trans (half_pos hτ) hx.1
      have hae2 : (mkDensity τ hτ).val =ᵐ[volume.restrict (Ioc (τ / 2) τ)]
          (mkDensity (τ / 2) (half_pos hτ)).val :=
        ae_restrict_of_ae_restrict_of_subset hsub2 hae
      have hint : ∫ x in Ioc (τ / 2) τ, (mkDensity τ hτ).val x =
          ∫ x in Ioc (τ / 2) τ, (mkDensity (τ / 2) (half_pos hτ)).val x :=
        integral_congr_ae hae2
      have hf_int : ∫ x in Ioc (τ / 2) τ, (mkDensity τ hτ).val x = (τ / 2) * τ⁻¹ := by
        have hsub3 : Ioc (τ / 2) τ ⊆ Ioc 0 τ := Ioc_subset_Ioc_left (half_pos hτ).le
        have heq : EqOn (mkDensity τ hτ).val (fun _ => τ⁻¹) (Ioc (τ / 2) τ) := fun x hx => by
          dsimp only [mkDensity]
          exact indicator_of_mem (hsub3 hx) _
        rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le (half_le_self hτ.le)]
        ring
      have hg_int : ∫ x in Ioc (τ / 2) τ, (mkDensity (τ / 2) (half_pos hτ)).val x = 0 := by
        have heq : EqOn (mkDensity (τ / 2) (half_pos hτ)).val (fun _ => 0) (Ioc (τ / 2) τ) :=
          fun x hx => by
            dsimp only [mkDensity]
            apply indicator_of_notMem
            simp only [mem_Ioc, not_and, not_le]
            intro _
            exact hx.1
        rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_zero]
      rw [hf_int, hg_int] at hint
      have hpos : 0 < (τ / 2) * τ⁻¹ := mul_pos (half_pos hτ) (inv_pos.mpr hτ)
      linarith
    · unfold OMA.S_mo_103199.partialVariation
      have heq : EqOn (fun x => |(mkDensity τ hτ).val x - (mkDensity (τ / 2) (half_pos hτ)).val x|)
          (fun _ => 0) (Ioi τ) := fun x hx => by
        have hx1 : x ∉ Ioc 0 τ := fun h => not_le.mpr hx h.2
        have hx2 : x ∉ Ioc 0 (τ / 2) := fun h => not_le.mpr (lt_trans (half_lt_self hτ) hx) h.2
        simp [mkDensity, indicator_of_notMem hx1, indicator_of_notMem hx2]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero]
