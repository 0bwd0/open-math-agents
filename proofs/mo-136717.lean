import OMAStatements.S_mo_136717

open Complex MeasureTheory
open scoped Real

theorem OMA.solution : type_of% @OMA.S_mo_136717.main := by
  intro Ω hΩ δ hδ
  refine ⟨?_, ?_⟩
  · intro t _ c _
    rw [zero_mul]
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  · intro A hA
    by_contra hA_pos
    push Not at hA_pos
    let M : ℕ := Nat.ceil (2 * Ω * δ) + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    have hΩ_le : Ω ≤ (M : ℝ) / (2 * δ) := by
      have hceil : 2 * Ω * δ ≤ (Nat.ceil (2 * Ω * δ) : ℝ) := Nat.le_ceil _
      have h1 : 2 * Ω * δ ≤ (M : ℝ) := by
        dsimp only [M]
        push_cast
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    let ε : ℝ := (A * δ) / (2 * (M : ℝ))
    have hε : 0 < ε := by positivity
    let N : ℕ := Nat.floor (Ω / (A * ε)) + 1
    have hN_gt : Ω / (A * ε) < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (Ω / (A * ε))
    let t : ℤ → ℝ := fun k => (k : ℝ) * δ
    have hsep : OMA.S_mo_136717.Separated δ t := by
      intro k l hkl
      dsimp only [t]
      have hsub : (k : ℝ) * δ - (l : ℝ) * δ = ((k - l : ℤ) : ℝ) * δ := by push_cast; ring
      rw [hsub, abs_mul, abs_of_pos hδ, ← Int.cast_abs]
      have h1 : (1 : ℝ) ≤ ((|k - l| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkl)
      nlinarith
    let c : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < N then 1 else 0
    let s : Finset ℤ := (Finset.range N).image (fun j : ℕ => (j : ℤ))
    have hc_supp : ∀ k, k ∉ s → c k = 0 := by
      intro k hk
      simp only [s, Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk
      simp only [c, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
      intro hk0
      by_contra hlt
      exact hk k.toNat (by omega) (Int.toNat_of_nonneg hk0)
    have hc_sum : Summable (fun k => ‖c k‖) := by
      refine summable_of_ne_finset_zero (s := s) fun k hk => ?_
      rw [hc_supp k hk, norm_zero]
    have htsum_c : ∑' k, ‖c k‖ = (N : ℝ) := by
      rw [tsum_eq_sum (s := s) (fun k hk => by rw [hc_supp k hk, norm_zero])]
      have hsum_s : ∑ k ∈ s, ‖c k‖ = ∑ k ∈ s, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [s, Finset.mem_image, Finset.mem_range] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        have hj' : 0 ≤ (j : ℤ) ∧ (j : ℤ) < N := ⟨by omega, by omega⟩
        simp [c, hj']
      rw [hsum_s, Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective,
        Finset.card_range, nsmul_eq_mul, mul_one]
    let S : ℝ → ℂ := fun f => ∑ j ∈ Finset.range N, exp (2 * ↑π * I * (j : ℝ) * δ * f)
    have htsum_S : ∀ f : ℝ, (∑' k, c k * exp (2 * ↑π * I * t k * f)) = S f := by
      intro f
      rw [tsum_eq_sum (s := s) (fun k hk => by rw [hc_supp k hk, zero_mul])]
      dsimp only [s, S]
      rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hj' : 0 ≤ (j : ℤ) ∧ (j : ℤ) < N := ⟨by omega, by omega⟩
      simp only [c, hj', and_self, ite_true, one_mul, t]
      push_cast
      ring_nf
    have hineq := hA t hsep c hc_sum
    rw [htsum_c] at hineq
    simp_rw [htsum_S] at hineq
    have hS_cont : Continuous S := by
      refine continuous_finsetSum _ fun j _ => Continuous.cexp ?_
      exact continuous_const.mul continuous_ofReal
    have h_quad : ∀ f : ℝ, ‖S f‖ ≤ ε * ‖S f‖ ^ 2 + 1 / (4 * ε) := by
      intro f
      have hsq : 0 ≤ (2 * ε * ‖S f‖ - 1) ^ 2 := sq_nonneg _
      have hmul : 4 * ε * ‖S f‖ ≤ 4 * ε * (ε * ‖S f‖ ^ 2) + 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 4 * ε)
      have h4ε : 4 * ε ≠ 0 := by positivity
      rwa [mul_div_cancel_left₀ _ h4ε, add_div, mul_div_cancel_left₀ _ h4ε] at hdiv
    have h_int1 : ∫ f in (-Ω)..Ω, ‖S f‖ ≤
        ∫ f in (-Ω)..Ω, (ε * ‖S f‖ ^ 2 + 1 / (4 * ε)) := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ (fun f _ => h_quad f)
      · exact hS_cont.norm.intervalIntegrable _ _
      · exact ((continuous_const.mul (hS_cont.norm.pow 2)).add continuous_const).intervalIntegrable _ _
    have h_int2 : ∫ f in (-Ω)..Ω, (ε * ‖S f‖ ^ 2 + 1 / (4 * ε)) =
        ε * (∫ f in (-Ω)..Ω, ‖S f‖ ^ 2) + (2 * Ω) / (4 * ε) := by
      have hadd : ∫ f in (-Ω)..Ω, (ε * ‖S f‖ ^ 2 + 1 / (4 * ε)) =
          (∫ f in (-Ω)..Ω, ε * ‖S f‖ ^ 2) + ∫ _ in (-Ω)..Ω, (1 / (4 * ε)) :=
        intervalIntegral.integral_add
          ((continuous_const.mul (hS_cont.norm.pow 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_neg_eq_add, smul_eq_mul]
      ring
    let L : ℝ := (M : ℝ) / (2 * δ)
    have h_int3 : ∫ f in (-Ω)..Ω, ‖S f‖ ^ 2 ≤ ∫ f in (-L)..L, ‖S f‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hΩ_le ?_ ?_
      · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
      · exact (hS_cont.norm.pow 2).intervalIntegrable _ _
    have h_sq_eq : ∀ f : ℝ, ‖S f‖ ^ 2 =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          Real.cos (2 * π * ((j : ℝ) - (k : ℝ)) * δ * f) := by
      intro f
      rw [← Complex.normSq_eq_norm_sq]
      have hconj : starRingEnd ℂ (S f) =
          ∑ k ∈ Finset.range N, exp (-(2 * ↑π * I * (k : ℝ) * δ * f)) := by
        simp only [S, map_sum, ← Complex.exp_conj]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      have hprod : starRingEnd ℂ (S f) * S f =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            exp (((2 * π * ((j : ℝ) - (k : ℝ)) * δ * f : ℝ) : ℂ) * I) := by
        rw [hconj, Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hre : Complex.normSq (S f) = (starRingEnd ℂ (S f) * S f).re := by
        have h := congr_arg Complex.re (Complex.normSq_eq_conj_mul_self (z := S f))
        simpa only [Complex.ofReal_re] using h
      rw [hre, hprod, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.exp_ofReal_mul_I_re]
    have h_int4 : ∫ f in (-L)..L, ‖S f‖ ^ 2 = (N : ℝ) * (2 * L) := by
      simp_rw [h_sq_eq]
      rw [intervalIntegral.integral_finsetSum]
      · have hsum_jk : ∀ j ∈ Finset.range N,
            (∫ f in (-L)..L, ∑ k ∈ Finset.range N,
              Real.cos (2 * π * ((j : ℝ) - (k : ℝ)) * δ * f)) = 2 * L := by
          intro j hj
          rw [intervalIntegral.integral_finsetSum]
          · rw [Finset.sum_eq_single j]
            · simp only [sub_self, mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
                sub_neg_eq_add, smul_eq_mul]
              ring
            · intro k _ hkj
              have hjk_ne : (j : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkj.symm)
              let c0 : ℝ := 2 * π * ((j : ℝ) - (k : ℝ)) * δ
              have hc0 : c0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hjk_ne) hδ.ne'
              have h_eq : (fun f : ℝ => Real.cos (2 * π * ((j : ℝ) - (k : ℝ)) * δ * f)) =
                  fun f => Real.cos (c0 * f) := rfl
              rw [h_eq, intervalIntegral.integral_comp_mul_left Real.cos hc0, integral_cos]
              have hsin1 : Real.sin (c0 * L) = 0 := by
                have harg : c0 * L = (((j : ℤ) - (k : ℤ)) * (M : ℤ) : ℤ) * π := by
                  dsimp only [c0, L]
                  push_cast
                  field_simp
                rw [harg]
                exact Real.sin_int_mul_pi _
              have hsin2 : Real.sin (c0 * -L) = 0 := by
                rw [mul_neg, Real.sin_neg, hsin1, neg_zero]
              rw [hsin1, hsin2, sub_self]
              simp only [smul_zero]
            · intro hj_mem
              exact absurd hj hj_mem
          · intro k _
            exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [Finset.sum_congr rfl hsum_jk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro j _
        exact (continuous_finsetSum _ fun k _ =>
          Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hε_L : ε * ((N : ℝ) * (2 * L)) = (A / 2) * (N : ℝ) := by
      dsimp only [ε, L]
      field_simp
    have h_final : A * (N : ℝ) ≤ (A / 2) * (N : ℝ) + Ω / (2 * ε) := by
      calc A * (N : ℝ) ≤ ∫ f in (-Ω)..Ω, ‖S f‖ := hineq
        _ ≤ ∫ f in (-Ω)..Ω, (ε * ‖S f‖ ^ 2 + 1 / (4 * ε)) := h_int1
        _ = ε * (∫ f in (-Ω)..Ω, ‖S f‖ ^ 2) + (2 * Ω) / (4 * ε) := h_int2
        _ ≤ ε * (∫ f in (-L)..L, ‖S f‖ ^ 2) + (2 * Ω) / (4 * ε) := by
            gcongr
        _ = ε * ((N : ℝ) * (2 * L)) + (2 * Ω) / (4 * ε) := by rw [h_int4]
        _ = (A / 2) * (N : ℝ) + Ω / (2 * ε) := by rw [hε_L]; ring
    have h_contra : Ω / (2 * ε) < (A / 2) * (N : ℝ) := by
      have := mul_lt_mul_of_pos_left hN_gt (by positivity : 0 < A / 2)
      have h1 : (A / 2) * (Ω / (A * ε)) = Ω / (2 * ε) := by
        field_simp
      linarith
    linarith
