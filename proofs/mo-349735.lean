import OMAStatements.S_mo_349735
import Mathlib

open OMA.S_mo_349735

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k _ hT₂ hM _
  unfold count
  set B : ℕ := ⌊2 * T₁⌋₊
  set D : ℕ := ⌊2 * Real.sqrt 2 * M / T₂ ^ k⌋₊
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI_card : I.card = 2 * B + 1 := by
    simp only [I, Int.card_Icc]
    omega
  refine le_trans (Finset.sum_le_card_nsmul (annulus T₂) _ ((2 * B + 1) * (D + 1)) ?_) ?_
  · intro z hz
    have hz_norm : T₂ < ‖(z : ℂ)‖ := by
      unfold annulus at hz
      rw [Finset.mem_filter] at hz
      exact hz.2.1
    set w : ℂ := (z : ℂ) ^ k
    have hw_norm : T₂ ^ k < ‖w‖ := by
      rw [norm_pow]
      exact pow_lt_pow_left₀ hz_norm hT₂.le (by omega)
    have hT2k_pos : 0 < T₂ ^ k := pow_pos hT₂ k
    have hmax_ge : T₂ ^ k / Real.sqrt 2 < max |w.re| |w.im| := by
      have hsq : ‖w‖ ^ 2 ≤ 2 * (max |w.re| |w.im|) ^ 2 := by
        have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        rw [hnorm]
        have h1 : w.re ^ 2 ≤ (max |w.re| |w.im|) ^ 2 := by
          rw [← sq_abs w.re]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
        have h2 : w.im ^ 2 ≤ (max |w.re| |w.im|) ^ 2 := by
          rw [← sq_abs w.im]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
        linarith
      have hsq2 : (T₂ ^ k) ^ 2 < 2 * (max |w.re| |w.im|) ^ 2 := by
        have : (T₂ ^ k) ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hw_norm hT2k_pos.le (by norm_num)
        linarith
      have hnn : 0 ≤ max |w.re| |w.im| := le_trans (abs_nonneg w.re) (le_max_left _ _)
      have hsq3 : (T₂ ^ k / Real.sqrt 2) ^ 2 < (max |w.re| |w.im|) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      nlinarith [div_pos hT2k_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    set S : Finset GaussianInt :=
      (annulus T₁).filter (fun x : GaussianInt => |((x : ℂ) * w).re| ≤ M)
    have hS_box : ∀ x ∈ S, x.re ∈ I ∧ x.im ∈ I := by
      intro x hx
      have hx_ann : x ∈ annulus T₁ := (Finset.mem_filter.mp hx).1
      unfold annulus at hx_ann
      rw [Finset.mem_filter] at hx_ann
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx_ann.1
      rw [Finset.mem_product] at hp
      subst hpx
      exact hp
    have hS_re : ∀ x ∈ S, |(x.re : ℝ) * w.re - (x.im : ℝ) * w.im| ≤ M := by
      intro x hx
      have h1 := (Finset.mem_filter.mp hx).2
      have hmul : ((x : ℂ) * w).re = (x.re : ℝ) * w.re - (x.im : ℝ) * w.im := by
        rw [Complex.mul_re]
        simp
      rwa [hmul] at h1
    rcases le_total |w.re| |w.im| with hle | hle
    · have him_gt : T₂ ^ k / Real.sqrt 2 < |w.im| := by
        rwa [max_eq_right hle] at hmax_ge
      have him_pos : 0 < |w.im| :=
        lt_trans (div_pos hT2k_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) him_gt
      have hdiv_le : 2 * M / |w.im| ≤ (D : ℝ) + 1 := by
        have hlt : 2 * M / |w.im| ≤ 2 * Real.sqrt 2 * M / T₂ ^ k := by
          rw [div_le_div_iff₀ him_pos hT2k_pos]
          have h1 : T₂ ^ k < |w.im| * Real.sqrt 2 :=
            (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp him_gt
          nlinarith
        have hfl := Nat.lt_floor_add_one (2 * Real.sqrt 2 * M / T₂ ^ k)
        linarith
      have hfib : S.card = ∑ a ∈ I, (S.filter (fun x => x.re = a)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : GaussianInt => x.re) (t := I)]
        intro x hx
        exact (hS_box x hx).1
      rw [hfib]
      refine le_trans (Finset.sum_le_card_nsmul I _ (D + 1) ?_) ?_
      · intro a _
        let F := S.filter (fun x => x.re = a)
        let imSet := F.image (fun x : GaussianInt => x.im)
        have hF_card : F.card = imSet.card := by
          symm
          refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          exact Zsqrtd.ext (hx'.trans hy'.symm) hxy
        rw [hF_card]
        by_cases hne : imSet.Nonempty
        · let b₀ := imSet.min' hne
          have hb₀ := Finset.min'_mem imSet hne
          have hsub : imSet ⊆ Finset.Icc b₀ (b₀ + (D : ℤ)) := by
            intro b hb
            rw [Finset.mem_Icc]
            have hle_b : b₀ ≤ b := Finset.min'_le imSet b hb
            refine ⟨hle_b, ?_⟩
            obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨x₀, hx₀F, hb₀_eq⟩ := Finset.mem_image.mp hb₀
            have h1 := hS_re x (Finset.mem_filter.mp hxF).1
            have h2 := hS_re x₀ (Finset.mem_filter.mp hx₀F).1
            rw [(Finset.mem_filter.mp hxF).2] at h1
            rw [(Finset.mem_filter.mp hx₀F).2, hb₀_eq] at h2
            have hdiff : ((x.im : ℝ) - (b₀ : ℝ)) * |w.im| ≤ 2 * M := by
              have hnn : (0 : ℝ) ≤ (x.im : ℝ) - (b₀ : ℝ) := by
                have : (b₀ : ℝ) ≤ (x.im : ℝ) := Int.cast_le.mpr hle_b
                linarith
              have heq : ((x.im : ℝ) - (b₀ : ℝ)) * w.im =
                  ((a : ℝ) * w.re - (b₀ : ℝ) * w.im) - ((a : ℝ) * w.re - (x.im : ℝ) * w.im) := by
                ring
              have htri : |((x.im : ℝ) - (b₀ : ℝ)) * w.im| ≤ 2 * M := by
                rw [heq]
                linarith [abs_sub ((a : ℝ) * w.re - (b₀ : ℝ) * w.im) ((a : ℝ) * w.re - (x.im : ℝ) * w.im)]
              rwa [abs_mul, abs_of_nonneg hnn] at htri
            have hratio : ((x.im - b₀ : ℤ) : ℝ) ≤ 2 * Real.sqrt 2 * M / T₂ ^ k := by
              have hstep : (x.im : ℝ) - (b₀ : ℝ) ≤ 2 * M / |w.im| := (le_div_iff₀ him_pos).mpr hdiff
              have hstep2 : 2 * M / |w.im| ≤ 2 * Real.sqrt 2 * M / T₂ ^ k := by
                rw [div_le_div_iff₀ him_pos hT2k_pos]
                have h1' : T₂ ^ k < |w.im| * Real.sqrt 2 :=
                  (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp him_gt
                nlinarith
              push_cast
              linarith
            have hnat : (x.im - b₀).toNat ≤ D := by
              apply Nat.le_floor
              have hnn : 0 ≤ x.im - b₀ := by omega
              have : ((x.im - b₀).toNat : ℝ) = ((x.im - b₀ : ℤ) : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg hnn
              linarith
            omega
          calc imSet.card ≤ (Finset.Icc b₀ (b₀ + (D : ℤ))).card := Finset.card_le_card hsub
            _ = D + 1 := by rw [Int.card_Icc]; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne]
      · rw [smul_eq_mul, hI_card]
    · have hre_gt : T₂ ^ k / Real.sqrt 2 < |w.re| := by
        rwa [max_eq_left hle] at hmax_ge
      have hre_pos : 0 < |w.re| :=
        lt_trans (div_pos hT2k_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))) hre_gt
      have hfib : S.card = ∑ b ∈ I, (S.filter (fun x => x.im = b)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : GaussianInt => x.im) (t := I)]
        intro x hx
        exact (hS_box x hx).2
      rw [hfib]
      refine le_trans (Finset.sum_le_card_nsmul I _ (D + 1) ?_) ?_
      · intro b _
        let F := S.filter (fun x => x.im = b)
        let reSet := F.image (fun x : GaussianInt => x.re)
        have hF_card : F.card = reSet.card := by
          symm
          refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          exact Zsqrtd.ext hxy (hx'.trans hy'.symm)
        rw [hF_card]
        by_cases hne : reSet.Nonempty
        · let a₀ := reSet.min' hne
          have ha₀ := Finset.min'_mem reSet hne
          have hsub : reSet ⊆ Finset.Icc a₀ (a₀ + (D : ℤ)) := by
            intro a ha
            rw [Finset.mem_Icc]
            have hle_a : a₀ ≤ a := Finset.min'_le reSet a ha
            refine ⟨hle_a, ?_⟩
            obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨x₀, hx₀F, ha₀_eq⟩ := Finset.mem_image.mp ha₀
            have h1 := hS_re x (Finset.mem_filter.mp hxF).1
            have h2 := hS_re x₀ (Finset.mem_filter.mp hx₀F).1
            rw [(Finset.mem_filter.mp hxF).2] at h1
            rw [(Finset.mem_filter.mp hx₀F).2, ha₀_eq] at h2
            have hdiff : ((x.re : ℝ) - (a₀ : ℝ)) * |w.re| ≤ 2 * M := by
              have hnn : (0 : ℝ) ≤ (x.re : ℝ) - (a₀ : ℝ) := by
                have : (a₀ : ℝ) ≤ (x.re : ℝ) := Int.cast_le.mpr hle_a
                linarith
              have heq : ((x.re : ℝ) - (a₀ : ℝ)) * w.re =
                  ((x.re : ℝ) * w.re - (b : ℝ) * w.im) - ((a₀ : ℝ) * w.re - (b : ℝ) * w.im) := by
                ring
              have htri : |((x.re : ℝ) - (a₀ : ℝ)) * w.re| ≤ 2 * M := by
                rw [heq]
                linarith [abs_sub ((x.re : ℝ) * w.re - (b : ℝ) * w.im) ((a₀ : ℝ) * w.re - (b : ℝ) * w.im)]
              rwa [abs_mul, abs_of_nonneg hnn] at htri
            have hratio : ((x.re - a₀ : ℤ) : ℝ) ≤ 2 * Real.sqrt 2 * M / T₂ ^ k := by
              have hstep : (x.re : ℝ) - (a₀ : ℝ) ≤ 2 * M / |w.re| := (le_div_iff₀ hre_pos).mpr hdiff
              have hstep2 : 2 * M / |w.re| ≤ 2 * Real.sqrt 2 * M / T₂ ^ k := by
                rw [div_le_div_iff₀ hre_pos hT2k_pos]
                have h1' : T₂ ^ k < |w.re| * Real.sqrt 2 :=
                  (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hre_gt
                nlinarith
              push_cast
              linarith
            have hnat : (x.re - a₀).toNat ≤ D := by
              apply Nat.le_floor
              have hnn : 0 ≤ x.re - a₀ := by omega
              have : ((x.re - a₀).toNat : ℝ) = ((x.re - a₀ : ℤ) : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg hnn
              linarith
            omega
          calc reSet.card ≤ (Finset.Icc a₀ (a₀ + (D : ℤ))).card := Finset.card_le_card hsub
            _ = D + 1 := by rw [Int.card_Icc]; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [hne]
      · rw [smul_eq_mul, hI_card]
  · rw [smul_eq_mul]
