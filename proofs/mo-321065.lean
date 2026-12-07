import OMAStatements.S_mo_321065
import Mathlib

open Filter Topology

namespace OMA.P_mo_321065

lemma exists_smul_eq_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : Submodule ℂ E) [FiniteDimensional ℂ L] (hL : Module.finrank ℂ L = 1)
    {u v : E} (hu : u ∈ L) (hv : v ∈ L) (hu0 : u ≠ 0) :
    ∃ c : ℂ, c • u = v := by
  let u' : L := ⟨u, hu⟩
  let v' : L := ⟨v, hv⟩
  have hu' : u' ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hspan : Submodule.span ℂ ({u'} : Set L) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hu', hL]
  have hv_mem : v' ∈ Submodule.span ℂ ({u'} : Set L) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  exact ⟨c, congrArg Subtype.val hc⟩

end OMA.P_mo_321065

theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  intro H _ _ _ M _ _ n L hL hcharts
  choose p v hp0 hp_nhds hv_diff hv_bound using hcharts
  have hopen : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ p x '' Metric.ball 0 (1 / 16 : ℝ) := by
    intro x
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (hp_nhds x)
    exact ⟨U, hU_open, hxU, hU_sub⟩
  choose U hU_open hxU hU_sub using hopen
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range fun x : ↥t => v x.1 0)
  have : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hV_closed : IsClosed (V : Set H) := Submodule.closed_of_finiteDimensional V
  have : CompleteSpace V := hV_closed.isComplete.completeSpace_coe
  refine ⟨V, inferInstance, ?_⟩
  intro y
  have hy_mem : ∃ x ∈ t, ∃ z ∈ Metric.ball (0 : Fin n → ℂ) (1 / 16 : ℝ), p x z = y := by
    have hyU : y ∈ ⋃ x ∈ t, U x := ht_cover (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop] at hyU
    obtain ⟨x, hxt, hyUx⟩ := hyU
    exact ⟨x, hxt, hU_sub x hyUx⟩
  obtain ⟨x₀, hx₀t, z₀, hz₀, hpz₀⟩ := hy_mem
  have hvz₀_mem : v x₀ z₀ ∈ L y := hpz₀ ▸ (hv_bound x₀ z₀ (by
    rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
    linarith)).1
  have hvz₀_ne : v x₀ z₀ ≠ 0 := by
    have hnorm := (hv_bound x₀ z₀ (by
      rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
      linarith)).2.1
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  have hvz₀_in_V : v x₀ z₀ ∈ V := by
    rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal]
    intro w hw
    let f : ↥t × ↥(Metric.ball (0 : Fin n → ℂ) (1 / 2 : ℝ)) → ℝ :=
      fun q => ‖inner ℂ w (v q.1.1 q.2.1)‖
    let S : ℝ := ⨆ q, f q
    have hbdd : BddAbove (Set.range f) := by
      refine ⟨‖w‖ * 2, ?_⟩
      rintro _ ⟨q, rfl⟩
      have hq_ball : q.2.1 ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
        have hq := q.2.2
        rw [Metric.mem_ball, dist_zero_right] at hq ⊢
        linarith
      calc ‖inner ℂ w (v q.1.1 q.2.1)‖
          ≤ ‖w‖ * ‖v q.1.1 q.2.1‖ := norm_inner_le_norm w _
        _ ≤ ‖w‖ * 2 := by
            gcongr
            exact (hv_bound q.1.1 q.2.1 hq_ball).2.2
    have hS_nonneg : 0 ≤ S := by
      have hx₀_ball : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) (1 / 2 : ℝ) := by
        simp [Metric.mem_ball]
      exact le_trans (norm_nonneg _)
        (le_ciSup hbdd (⟨x₀, hx₀t⟩, ⟨0, hx₀_ball⟩))
    have h_small : ∀ (x : M) (hxt : x ∈ t) (z : Fin n → ℂ),
        z ∈ Metric.ball (0 : Fin n → ℂ) (1 / 16 : ℝ) →
        ‖inner ℂ w (v x z)‖ ≤ (1 / 8 : ℝ) * S := by
      intro x hxt z hz
      by_cases hz0 : z = 0
      · subst hz0
        have hv0_mem : v x 0 ∈ V := Submodule.subset_span ⟨⟨x, hxt⟩, rfl⟩
        have hinner0 : inner ℂ w (v x 0) = 0 := by
          rw [← inner_conj_symm, hw (v x 0) hv0_mem, map_zero]
        rw [hinner0, norm_zero]
        positivity
      · let u : Fin n → ℂ := ‖z‖⁻¹ • z
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
        let φ : ℂ → ℂ := fun ζ => inner ℂ w (v x (ζ • u))
        have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) := by
          have h1 : DifferentiableOn ℂ (fun ζ : ℂ => ζ • u) (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) :=
            (differentiable_id.smul_const u).differentiableOn
          have h2 : Set.MapsTo (fun ζ : ℂ => ζ • u) (Metric.ball (0 : ℂ) (1 / 2 : ℝ))
              (Metric.ball (0 : Fin n → ℂ) 1) := by
            intro ζ hζ
            rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
            rw [norm_smul, hu_norm, mul_one]
            linarith
          have h3 : DifferentiableOn ℂ (fun ζ : ℂ => v x (ζ • u))
              (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) :=
            (hv_diff x).comp h1 h2
          exact (innerSL ℂ w).differentiable.comp_differentiableOn h3
        have hφ0 : φ 0 = 0 := by
          simp only [φ, zero_smul]
          rw [← inner_conj_symm, hw (v x 0) (Submodule.subset_span ⟨⟨x, hxt⟩, rfl⟩), map_zero]
        have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) (1 / 2 : ℝ))
            (Metric.closedBall (φ 0) S) := by
          intro ζ hζ
          rw [Metric.mem_closedBall, hφ0, dist_zero_right]
          have hζ_ball : ζ • u ∈ Metric.ball (0 : Fin n → ℂ) (1 / 2 : ℝ) := by
            rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
            rw [norm_smul, hu_norm, mul_one]
            exact hζ
          exact le_ciSup hbdd (⟨x, hxt⟩, ⟨ζ • u, hζ_ball⟩)
        let ζ₀ : ℂ := (‖z‖ : ℂ)
        have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) (1 / 2 : ℝ) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
          rw [Metric.mem_ball, dist_zero_right] at hz
          linarith
        have hschwarz := Complex.norm_dslope_le_div_of_mapsTo_ball hφ_diff hφ_maps hζ₀_ball
        have hζ₀_ne : ζ₀ ≠ 0 := by
          simp only [ζ₀, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
          exact hz0
        have hsmul : ζ₀ • u = z := by
          dsimp [ζ₀, u]
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_smul]
        have hdslope : dslope φ 0 ζ₀ = ζ₀⁻¹ * φ ζ₀ := by
          rw [dslope_of_ne φ hζ₀_ne, slope_def_field, hφ0, sub_zero, sub_zero, inv_mul_eq_div]
        rw [hdslope, norm_mul, norm_inv] at hschwarz
        have hnorm_ζ₀ : ‖ζ₀‖ = ‖z‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        rw [hnorm_ζ₀] at hschwarz
        have hz_lt : ‖z‖ < 1 / 16 := by
          simpa [Metric.mem_ball, dist_zero_right] using hz
        have hφζ₀ : φ ζ₀ = inner ℂ w (v x z) := by
          dsimp [φ]
          rw [hsmul]
        rw [← hφζ₀]
        calc ‖φ ζ₀‖ = ‖z‖ * (‖z‖⁻¹ * ‖φ ζ₀‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_mul]
          _ ≤ (1 / 16 : ℝ) * (S / (1 / 2 : ℝ)) :=
              mul_le_mul (le_of_lt hz_lt) hschwarz (by positivity) (by positivity)
          _ = (1 / 8 : ℝ) * S := by ring
    have hS_le : S ≤ (1 / 2 : ℝ) * S := by
      have : Nonempty (↥t × ↥(Metric.ball (0 : Fin n → ℂ) (1 / 2 : ℝ))) :=
        ⟨(⟨x₀, hx₀t⟩, ⟨0, by simp [Metric.mem_ball]⟩)⟩
      apply ciSup_le
      rintro ⟨⟨x, hxt⟩, ⟨ζ, hζ⟩⟩
      have hζ_ball : ζ ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
        linarith
      have hpζ : p x ζ ∈ ⋃ x' ∈ t, U x' := ht_cover (Set.mem_univ (p x ζ))
      simp only [Set.mem_iUnion, exists_prop] at hpζ
      obtain ⟨x', hx't, hpx'⟩ := hpζ
      obtain ⟨z', hz', hpz'⟩ := hU_sub x' hpx'
      have hz'_ball : z' ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hz' ⊢
        linarith
      have hv1 : v x ζ ∈ L (p x ζ) := (hv_bound x ζ hζ_ball).1
      have hv2 : v x' z' ∈ L (p x ζ) := hpz' ▸ (hv_bound x' z' hz'_ball).1
      have hv2_ne : v x' z' ≠ 0 := by
        have hb := (hv_bound x' z' hz'_ball).2.1
        intro h0
        rw [h0, norm_zero] at hb
        linarith
      have := (hL (p x ζ)).2
      obtain ⟨c, hc⟩ := OMA.P_mo_321065.exists_smul_eq_of_finrank_eq_one (L (p x ζ))
        (hL (p x ζ)).1 hv2 hv1 hv2_ne
      have hc_norm : ‖c‖ ≤ 4 := by
        have h1 : ‖v x ζ‖ ≤ 2 := (hv_bound x ζ hζ_ball).2.2
        have h2 : (1 / 2 : ℝ) ≤ ‖v x' z'‖ := (hv_bound x' z' hz'_ball).2.1
        rw [← hc, norm_smul] at h1
        have hpos : (0 : ℝ) < ‖v x' z'‖ := by linarith
        nlinarith
      change ‖inner ℂ w (v x ζ)‖ ≤ (1 / 2 : ℝ) * S
      rw [← hc, inner_smul_right, norm_mul]
      calc ‖c‖ * ‖inner ℂ w (v x' z')‖
          ≤ 4 * ((1 / 8 : ℝ) * S) := by
            gcongr
            exact h_small x' hx't z' hz'
        _ = (1 / 2 : ℝ) * S := by ring
    have hS0 : S = 0 := by linarith
    have hz₀_half : z₀ ∈ Metric.ball (0 : Fin n → ℂ) (1 / 2 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
      linarith
    have hle0 : ‖inner ℂ w (v x₀ z₀)‖ ≤ 0 := by
      calc ‖inner ℂ w (v x₀ z₀)‖ ≤ S := le_ciSup hbdd (⟨x₀, hx₀t⟩, ⟨z₀, hz₀_half⟩)
        _ = 0 := hS0
    exact norm_le_zero_iff.mp hle0
  intro u hu
  have := (hL y).2
  obtain ⟨c, hc⟩ := OMA.P_mo_321065.exists_smul_eq_of_finrank_eq_one (L y) (hL y).1
    hvz₀_mem hu hvz₀_ne
  rw [← hc]
  exact V.smul_mem c hvz₀_in_V
