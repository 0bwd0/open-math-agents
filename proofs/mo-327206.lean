import OMAStatements.S_mo_327206
import Mathlib

open OMA.S_mo_327206 MeasureTheory Set

private lemma linFunc_eq_inner (hE f : L2Unit) :
    linFunc hE f = @inner ℝ L2Unit _ hE f := by
  unfold linFunc
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [L2.inner_def]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro S _hS_range _hS_closed hS_conv hS_zero hS_nontriv hS_fd f₀ hf₀
  let V : Submodule ℝ L2Unit := Submodule.span ℝ S
  have : FiniteDimensional ℝ V := hS_fd
  let A : Set V := ((↑) : V → L2Unit) ⁻¹' S
  have hA_conv : Convex ℝ A := hS_conv.linear_preimage V.subtype
  have hA_zero : (0 : V) ∈ A := hS_zero
  have hA_ne : A.Nonempty := ⟨0, hA_zero⟩
  have hA_span : Submodule.span ℝ A = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have h_img : V.subtype '' A = S := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩
    rw [h_img]
  have hA_affine : affineSpan ℝ A = ⊤ := by
    have h_eq : ({(0 : V)} ∪ (fun v : V => v +ᵥ (0 : V)) '' A) = A := by
      ext v
      simp [hA_zero]
    rw [← h_eq]
    apply affineSpan_singleton_union_vadd_eq_top_of_span_eq_top (0 : V)
    rw [Subtype.range_coe_subtype]
    exact hA_span
  have hA_int_ne : (interior A).Nonempty := by
    obtain ⟨x, hx⟩ := hA_ne.intrinsicInterior hA_conv
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_interior.mp hy
    obtain ⟨W, hW_open, hWU⟩ := isOpen_induced_iff.mp hU_open
    refine ⟨(y : V), mem_interior.mpr ⟨W, ?_, hW_open, ?_⟩⟩
    · intro w hw
      have hw_mem : w ∈ affineSpan ℝ A := by
        rw [hA_affine]
        trivial
      have hwU : (⟨w, hw_mem⟩ : affineSpan ℝ A) ∈ U := by
        rw [← hWU]
        exact hw
      exact hU_sub hwU
    · have : y ∈ ((↑) : affineSpan ℝ A → V) ⁻¹' W := by
        rw [hWU]
        exact hyU
      exact this
  let x₀ : V := ⟨f₀, Submodule.subset_span hf₀.1⟩
  have hx₀_not_int : x₀ ∉ interior A := by
    intro hx₀_int
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    obtain ⟨g, hgS, hgf⟩ := hS_nontriv.exists_ne f₀
    let y : V := ⟨g, Submodule.subset_span hgS⟩
    have hyx : y - x₀ ≠ 0 := by
      intro h
      apply hgf
      have : y = x₀ := sub_eq_zero.mp h
      exact congrArg Subtype.val this
    have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr hyx
    let t : ℝ := r / (2 * ‖y - x₀‖)
    have ht_pos : 0 < t := by positivity
    let x₁ : V := x₀ + t • (y - x₀)
    let x₂ : V := x₀ - t • (y - x₀)
    have hx₁_A : x₁ ∈ A := by
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x₁ - x₀ = t • (y - x₀) := add_sub_cancel_left x₀ _
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hne : ‖y - x₀‖ ≠ 0 := hnorm_pos.ne'
      calc t * ‖y - x₀‖ = r / 2 := by
            dsimp [t]
            rw [div_mul_eq_mul_div]
            exact mul_div_mul_right r 2 hne
        _ < r := half_lt_self hr_pos
    have hx₂_A : x₂ ∈ A := by
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x₂ - x₀ = -(t • (y - x₀)) := sub_sub_cancel_left x₀ _
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hne : ‖y - x₀‖ ≠ 0 := hnorm_pos.ne'
      calc t * ‖y - x₀‖ = r / 2 := by
            dsimp [t]
            rw [div_mul_eq_mul_div]
            exact mul_div_mul_right r 2 hne
        _ < r := half_lt_self hr_pos
    have h_seg : f₀ ∈ openSegment ℝ (x₁ : L2Unit) (x₂ : L2Unit) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = x₀ := by
        dsimp [x₁, x₂]
        module
      exact congrArg Subtype.val hmid
    have h_ext := (mem_extremePoints.mp hf₀).2 (x₁ : L2Unit) hx₁_A (x₂ : L2Unit) hx₂_A h_seg
    have hx₁₂ : x₁ = x₂ := Subtype.ext (h_ext.1.trans h_ext.2.symm)
    have h_zero : (2 * t) • (y - x₀) = 0 := by
      have h1 : x₁ - x₂ = 0 := sub_eq_zero.mpr hx₁₂
      have h2 : x₁ - x₂ = (2 * t) • (y - x₀) := by
        dsimp [x₁, x₂]
        module
      rwa [h2] at h1
    rcases smul_eq_zero.mp h_zero with h2t | hsub
    · linarith
    · exact hyx hsub
  obtain ⟨L, hL_ne, hL_max⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hA_conv hx₀_not_int hA_int_ne
  have hL_strict : ∃ a ∈ A, L a < L x₀ := by
    obtain ⟨a₀, ha₀_int⟩ := hA_int_ne
    have ha₀_A : a₀ ∈ A := interior_subset ha₀_int
    by_cases hlt : L a₀ < L x₀
    · exact ⟨a₀, ha₀_A, hlt⟩
    · exfalso
      have heq : L a₀ = L x₀ := le_antisymm (hL_max a₀ ha₀_A) (not_lt.mp hlt)
      have hv_ex : ∃ v : V, 0 < L v := by
        by_contra hall
        push Not at hall
        apply hL_ne
        ext v
        have h1 : L v ≤ 0 := hall v
        have h2 : L (-v) ≤ 0 := hall (-v)
        rw [map_neg] at h2
        change L v = 0
        linarith
      obtain ⟨v, hv_pos⟩ := hv_ex
      have hv_ne : v ≠ 0 := by
        intro h
        rw [h, map_zero] at hv_pos
        exact lt_irrefl 0 hv_pos
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha₀_int)
      let ε : ℝ := r / (2 * ‖v‖)
      have hε_pos : 0 < ε := by positivity
      have h_mem : a₀ + ε • v ∈ A := by
        apply hr_ball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε_pos.le]
        have hne : ‖v‖ ≠ 0 := hv_norm.ne'
        calc ε * ‖v‖ = r / 2 := by
              dsimp [ε]
              rw [div_mul_eq_mul_div]
              exact mul_div_mul_right r 2 hne
          _ < r := half_lt_self hr_pos
      have h_le : L (a₀ + ε • v) ≤ L x₀ := hL_max _ h_mem
      rw [map_add, map_smul, smul_eq_mul, heq] at h_le
      nlinarith
  let hV : V := (InnerProductSpace.toDual ℝ V).symm L
  let hE : L2Unit := (hV : L2Unit)
  have h_eval : ∀ (a : V), linFunc hE (a : L2Unit) = L a := by
    intro a
    rw [linFunc_eq_inner]
    change @inner ℝ V _ hV a = L a
    exact InnerProductSpace.toDual_symm_apply
  have h_int : IntegrableOn hE (Icc (0 : ℝ) 1) volume := by
    exact (Lp.memLp hE).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h_le_all : ∀ f ∈ S, linFunc hE f ≤ linFunc hE f₀ := by
    intro f hf
    let a : V := ⟨f, Submodule.subset_span hf⟩
    have h1 : linFunc hE f = L a := h_eval a
    have h2 : linFunc hE f₀ = L x₀ := h_eval x₀
    rw [h1, h2]
    exact hL_max a hf
  refine ⟨hE, h_int, ?_, h_le_all, ?_⟩
  · apply csSup_le
    · exact ⟨linFunc hE 0, 0, hS_zero, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact h_le_all f hf
  · obtain ⟨a, haA, ha_lt⟩ := hL_strict
    refine ⟨(a : L2Unit), haA, ?_⟩
    rw [h_eval a, h_eval x₀]
    exact ha_lt
