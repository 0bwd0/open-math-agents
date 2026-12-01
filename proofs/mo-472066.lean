import OMAStatements.S_mo_472066
import Mathlib

open OMA.S_mo_472066
open scoped Topology

private noncomputable def ceRho (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 / (10 * ((n : ℝ) + 1) ^ 2)) * Real.sin (((n : ℝ) + 1) * p.1)

private lemma ceRho_contDiff (n : ℕ) : ContDiff ℝ ⊤ (ceRho n) := by
  unfold ceRho
  fun_prop

private lemma ceRho_abs_le (n : ℕ) (p : ℝ × ℝ) : |ceRho n p| ≤ 1 / 10 := by
  unfold ceRho
  rw [abs_mul]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : |1 / (10 * ((n : ℝ) + 1) ^ 2)| ≤ 1 / 10 := by
    rw [abs_of_pos (by positivity)]
    have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h2 : |Real.sin (((n : ℝ) + 1) * p.1)| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [abs_nonneg (1 / (10 * ((n : ℝ) + 1) ^ 2)), abs_nonneg (Real.sin (((n : ℝ) + 1) * p.1))]

private lemma ceRho_fderiv (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (ceRho n)
      (((1 / (10 * ((n : ℝ) + 1))) * Real.cos (((n : ℝ) + 1) * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  unfold ceRho
  have hk : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((n : ℝ) + 1) * q.1)
      (((n : ℝ) + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul ((n : ℝ) + 1)
  have h2 := (Real.hasDerivAt_sin (((n : ℝ) + 1) * p.1)).comp_hasFDerivAt p h1
  have h3 := h2.const_mul (1 / (10 * ((n : ℝ) + 1) ^ 2))
  refine h3.congr_fderiv ?_
  simp only [smul_smul]
  congr 1
  field_simp

private lemma ceRho_dxx (n : ℕ) (p : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (ceRho n) p ![(1, 0), (1, 0)] =
      -(1 / 10) * Real.sin (((n : ℝ) + 1) * p.1) := by
  have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (ceRho n)) p :=
    ((ceRho_contDiff n).differentiable_iteratedFDeriv (by simp)) p
  have h_it1 : (fun y => iteratedFDeriv ℝ 1 (ceRho n) y ![(1, 0)]) =
      fun y => (1 / (10 * ((n : ℝ) + 1))) * Real.cos (((n : ℝ) + 1) * y.1) := by
    ext y
    rw [iteratedFDeriv_one_apply, (ceRho_fderiv n y).fderiv]
    simp
  rw [hd1.iteratedFDeriv_succ_apply_left']
  change fderiv ℝ (fun y => iteratedFDeriv ℝ 1 (ceRho n) y ![(1, 0)]) p (1, 0) = _
  rw [h_it1]
  have h_fderiv : HasFDerivAt (fun y : ℝ × ℝ => (1 / (10 * ((n : ℝ) + 1))) * Real.cos (((n : ℝ) + 1) * y.1))
      ((-(1 / 10) * Real.sin (((n : ℝ) + 1) * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((n : ℝ) + 1) * q.1)
        (((n : ℝ) + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul ((n : ℝ) + 1)
    have h2 := (Real.hasDerivAt_cos (((n : ℝ) + 1) * p.1)).comp_hasFDerivAt p h1
    have h3 := h2.const_mul (1 / (10 * ((n : ℝ) + 1)))
    refine h3.congr_fderiv ?_
    have hk : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [smul_smul]
    congr 1
    field_simp
  rw [h_fderiv.fderiv]
  simp

private lemma ceRho_laplacian (n : ℕ) (p : ℝ × ℝ) :
    laplacian (ceRho n) p = -(1 / 10) * Real.sin (((n : ℝ) + 1) * p.1) := by
  unfold laplacian
  have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (ceRho n)) p :=
    ((ceRho_contDiff n).differentiable_iteratedFDeriv (by simp)) p
  have h_it2 : (fun y => iteratedFDeriv ℝ 1 (ceRho n) y ![(0, 1)]) = fun _ => 0 := by
    ext y
    rw [iteratedFDeriv_one_apply, (ceRho_fderiv n y).fderiv]
    simp
  have h_dyy : iteratedFDeriv ℝ 2 (ceRho n) p ![(0, 1), (0, 1)] = 0 := by
    rw [hd1.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun y => iteratedFDeriv ℝ 1 (ceRho n) y ![(0, 1)]) p (0, 1) = _
    rw [h_it2]
    simp
  rw [ceRho_dxx, h_dyy, add_zero]

private lemma ceRho_curvature (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ unitDisk) :
    -2 ≤ gaussianCurvature (ceRho n) p ∧ gaussianCurvature (ceRho n) p ≤ -(1 / 2) := by
  unfold gaussianCurvature
  rw [ceRho_laplacian]
  have h_abs : |ceRho n p| ≤ 1 / 10 := ceRho_abs_le n p
  have h_rho_lo : -(1 / 10 : ℝ) ≤ -ceRho n p := by linarith [abs_le.mp h_abs]
  have h_rho_hi : -ceRho n p ≤ (1 / 10 : ℝ) := by linarith [abs_le.mp h_abs]
  have h_exp_lo : (4 / 5 : ℝ) ≤ Real.exp (-ceRho n p) := by
    have h1 : Real.exp (-(1 / 10 : ℝ)) ≤ Real.exp (-ceRho n p) := Real.exp_le_exp.mpr h_rho_lo
    have h2 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
      have := Real.one_sub_le_exp_neg (1 / 10 : ℝ)
      linarith
    linarith
  have h_exp_hi : Real.exp (-ceRho n p) ≤ (5 / 4 : ℝ) := by
    have h1 : Real.exp (-ceRho n p) ≤ Real.exp (1 / 10 : ℝ) := Real.exp_le_exp.mpr h_rho_hi
    have h2 : Real.exp (1 / 10 : ℝ) ≤ (5 / 4 : ℝ) := by
      have h_lin : 1 - (1 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := Real.one_sub_le_exp_neg (1 / 10)
      have h_inv : Real.exp (1 / 10 : ℝ) = (Real.exp (-(1 / 10 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [h_inv, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      nlinarith
    linarith
  have hp_lt : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  have hp_nonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
  have h_r : 0 ≤ (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 / 8 ∧ (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 / 8 ≤ 1 / 8 := by
    constructor <;> nlinarith
  have h_sin : |Real.sin (((n : ℝ) + 1) * p.1)| ≤ 1 := Real.abs_sin_le_one _
  have h_lap : |(1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 / 8 * (-(1 / 10) * Real.sin (((n : ℝ) + 1) * p.1))| ≤ 1 / 80 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h_r.1]
    have : |-(1 / 10 : ℝ)| = 1 / 10 := by norm_num
    rw [this]
    nlinarith [abs_nonneg (Real.sin (((n : ℝ) + 1) * p.1))]
  have h_fac_lo : -(9 / 8 : ℝ) ≤ -1 - (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 / 8 * (-(1 / 10) * Real.sin (((n : ℝ) + 1) * p.1)) := by
    linarith [abs_le.mp h_lap]
  have h_fac_hi : -1 - (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 / 8 * (-(1 / 10) * Real.sin (((n : ℝ) + 1) * p.1)) ≤ -(7 / 8 : ℝ) := by
    linarith [abs_le.mp h_lap]
  constructor <;> nlinarith [Real.exp_pos (-ceRho n p)]

private lemma isCompact_closedDisk (R : ℝ) (hR : R < 1) :
    IsCompact { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R } ∧
      { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R } ⊆ unitDisk := by
  refine ⟨?_, fun p hp => lt_of_le_of_lt hp hR⟩
  have h_closed : IsClosed { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R } :=
    isClosed_le (by fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) 1) h_closed ?_
  intro p hp
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  have hp_lt : p.1 ^ 2 + p.2 ^ 2 < 1 := lt_of_le_of_lt hp hR
  have h1 : |p.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.2]
  have h2 : |p.2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.1]
  exact max_le h1 h2

private lemma ceRho_complete (n : ℕ) : isCompleteMetric (ceRho n) := by
  intro γ hγ_diff hγ_mem hγ_esc L
  let M : ℝ := max L 0 + 1
  have hM_pos : 0 < M := by positivity
  let r0 : ℝ := (γ 0).1 ^ 2 + (γ 0).2 ^ 2
  have hr0_lt : r0 < 1 := hγ_mem 0 ⟨le_refl 0, zero_lt_one⟩
  let R : ℝ := 1 - (1 - r0) * Real.exp (-2 * M)
  have hR_lt : R < 1 := by
    have : 0 < (1 - r0) * Real.exp (-2 * M) := mul_pos (sub_pos.mpr hr0_lt) (Real.exp_pos _)
    linarith
  have hR_gt : r0 < R := by
    have h_exp_lt : Real.exp (-2 * M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have : (1 - r0) * Real.exp (-2 * M) < 1 - r0 := mul_lt_of_lt_one_right (sub_pos.mpr hr0_lt) h_exp_lt
    linarith
  obtain ⟨hK_comp, hK_sub⟩ := isCompact_closedDisk R hR_lt
  obtain ⟨t₀, ht₀_mem, ht₀_esc⟩ := hγ_esc { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R } hK_sub hK_comp
  refine ⟨t₀, ht₀_mem, ?_⟩
  have hT_gt : R < (γ t₀).1 ^ 2 + (γ t₀).2 ^ 2 := by
    have hnot := ht₀_esc t₀ ⟨le_refl t₀, ht₀_mem.2⟩
    exact lt_of_not_ge hnot
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have ht₀_eq : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀_mem.1
    rw [ht₀_eq] at hT_gt
    exact absurd hT_gt (not_lt.mpr (le_of_lt hR_gt))
  let g : ℝ → ℝ := fun t => -Real.log (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))
  have hIcc_sub : Set.Icc 0 t₀ ⊆ Set.Ico 0 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₀_mem.2⟩
  have hγ_Icc : ContDiffOn ℝ 1 γ (Set.Icc 0 t₀) := hγ_diff.mono hIcc_sub
  have hg_diff : ContDiffOn ℝ 1 g (Set.Icc 0 t₀) := by
    refine ContDiffOn.neg ?_
    refine ContDiffOn.log ?_ ?_
    · have h1 : ContDiffOn ℝ 1 (fun t => (γ t).1) (Set.Icc 0 t₀) :=
        contDiff_fst.comp_contDiffOn hγ_Icc
      have h2 : ContDiffOn ℝ 1 (fun t => (γ t).2) (Set.Icc 0 t₀) :=
        contDiff_snd.comp_contDiffOn hγ_Icc
      exact contDiffOn_const.sub ((h1.pow 2).add (h2.pow 2))
    · intro t ht
      have ht_mem := hγ_mem t (hIcc_sub ht)
      exact ne_of_gt (sub_pos.mpr ht_mem)
  have h_ftc : ∫ t in (0 : ℝ)..t₀, deriv g t = g t₀ - g 0 :=
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_diff ht₀_mem.1
  have hg_val : 2 * M < g t₀ - g 0 := by
    dsimp [g]
    have h1 : 0 < 1 - ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2) := sub_pos.mpr (hγ_mem t₀ ht₀_mem)
    have h2 : 1 - ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2) < (1 - r0) * Real.exp (-2 * M) := by
      dsimp [R] at hT_gt
      linarith
    have h3 : Real.log (1 - ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2)) < Real.log ((1 - r0) * Real.exp (-2 * M)) :=
      Real.log_lt_log h1 h2
    rw [Real.log_mul (ne_of_gt (sub_pos.mpr hr0_lt)) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h3
    change Real.log (1 - ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2)) < Real.log (1 - r0) + -2 * M at h3
    dsimp [r0] at h3
    linarith
  let rhs : ℝ → ℝ := fun t =>
    Real.exp (ceRho n (γ t) / 2) * (2 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
      Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2)
  let rhsW : ℝ → ℝ := fun t =>
    Real.exp (ceRho n (γ t) / 2) * (2 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
      Real.sqrt ((derivWithin (fun s => (γ s).1) (Set.Icc 0 t₀) t) ^ 2 +
        (derivWithin (fun s => (γ s).2) (Set.Icc 0 t₀) t) ^ 2)
  have h_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Icc 0 t₀ →
      (1 / 2) * deriv g t ≤ rhs t ∧ rhs t = rhsW t := by
    have h_diff_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∉ ({0, t₀} : Set ℝ) := by
      rw [MeasureTheory.ae_iff]
      have h_eq : {a : ℝ | ¬a = 0 → a = t₀} = ({0, t₀} : Set ℝ) := by
        ext a
        simp [or_iff_not_imp_left]
      simpa [h_eq] using (Set.Countable.measure_zero (Set.to_countable ({0, t₀} : Set ℝ)) MeasureTheory.volume)
    filter_upwards [h_diff_ae] with t ht_not ht_Icc
    have ht_Ioo : t ∈ Set.Ioo 0 t₀ :=
      ⟨lt_of_le_of_ne ht_Icc.1 (fun h => ht_not (by simp [← h])),
       lt_of_le_of_ne ht_Icc.2 (fun h => ht_not (by simp [h]))⟩
    have hIoo_sub : Set.Ioo 0 t₀ ⊆ Set.Icc 0 t₀ := Set.Ioo_subset_Icc_self
    have hγ_at : DifferentiableAt ℝ γ t :=
      (hγ_Icc.differentiableOn (by simp)).differentiableAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_Ioo) hIoo_sub)
    have h1_at : DifferentiableAt ℝ (fun s => (γ s).1) t := differentiableAt_fst.comp t hγ_at
    have h2_at : DifferentiableAt ℝ (fun s => (γ s).2) t := differentiableAt_snd.comp t hγ_at
    have h_dw1 : derivWithin (fun s => (γ s).1) (Set.Icc 0 t₀) t = deriv (fun s => (γ s).1) t :=
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_Ioo) hIoo_sub)
    have h_dw2 : derivWithin (fun s => (γ s).2) (Set.Icc 0 t₀) t = deriv (fun s => (γ s).2) t :=
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_Ioo) hIoo_sub)
    refine ⟨?_, by dsimp [rhs, rhsW]; rw [h_dw1, h_dw2]⟩
    have hd1 : HasDerivAt (fun s => (γ s).1) (deriv (fun s => (γ s).1) t) t := h1_at.hasDerivAt
    have hd2 : HasDerivAt (fun s => (γ s).2) (deriv (fun s => (γ s).2) t) t := h2_at.hasDerivAt
    have hd_sq : HasDerivAt (fun s => 1 - ((γ s).1 ^ 2 + (γ s).2 ^ 2))
        (-(2 * (γ t).1 * deriv (fun s => (γ s).1) t + 2 * (γ t).2 * deriv (fun s => (γ s).2) t)) t := by
      have ha := (hd1.pow 2).add (hd2.pow 2)
      exact ((hasDerivAt_const t 1).sub ha).congr_deriv (by norm_num)
    have ht_mem := hγ_mem t (hIcc_sub (hIoo_sub ht_Ioo))
    have h_den_pos : 0 < 1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2) := sub_pos.mpr ht_mem
    have hd_g : HasDerivAt g
        ((2 * ((γ t).1 * deriv (fun s => (γ s).1) t + (γ t).2 * deriv (fun s => (γ s).2) t)) /
          (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) t :=
      ((hd_sq.log (ne_of_gt h_den_pos)).neg).congr_deriv (by ring)
    rw [hd_g.deriv]
    have h_cs : (γ t).1 * deriv (fun s => (γ s).1) t + (γ t).2 * deriv (fun s => (γ s).2) t ≤
        Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2) := by
      have h_sq_cs : ((γ t).1 * deriv (fun s => (γ s).1) t + (γ t).2 * deriv (fun s => (γ s).2) t) ^ 2 ≤
          ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
            ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2) := by
        nlinarith [sq_nonneg ((γ t).1 * deriv (fun s => (γ s).2) t - (γ t).2 * deriv (fun s => (γ s).1) t)]
      have h_le1 : ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
          ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2) ≤
          (deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2 := by
        nlinarith [sq_nonneg (deriv (fun s => (γ s).1) t), sq_nonneg (deriv (fun s => (γ s).2) t)]
      exact (Real.le_sqrt_of_sq_le (le_trans h_sq_cs h_le1))
    have h_exp_ge : (1 / 2 : ℝ) ≤ Real.exp (ceRho n (γ t) / 2) := by
      have h_abs := ceRho_abs_le n (γ t)
      have h_ge : -(1 / 20 : ℝ) ≤ ceRho n (γ t) / 2 := by linarith [abs_le.mp h_abs]
      have h1 : Real.exp (-(1 / 20 : ℝ)) ≤ Real.exp (ceRho n (γ t) / 2) := Real.exp_le_exp.mpr h_ge
      have h2 : (1 / 2 : ℝ) ≤ 1 - (1 / 20 : ℝ) := by norm_num
      have h3 : 1 - (1 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := Real.one_sub_le_exp_neg (1 / 20)
      linarith
    have h_sqrt_nn : 0 ≤ Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2) :=
      Real.sqrt_nonneg _
    have h_step1 : (1 / 2) * ((2 * ((γ t).1 * deriv (fun s => (γ s).1) t + (γ t).2 * deriv (fun s => (γ s).2) t)) /
        (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) ≤
        (1 / 2) * ((2 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
          Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2)) := by
      have h_div : 0 ≤ 1 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2)) := div_nonneg zero_le_one (le_of_lt h_den_pos)
      calc (1 / 2) * ((2 * ((γ t).1 * deriv (fun s => (γ s).1) t + (γ t).2 * deriv (fun s => (γ s).2) t)) /
            (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2)))
          = (1 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
              ((γ t).1 * deriv (fun s => (γ s).1) t + (γ t).2 * deriv (fun s => (γ s).2) t) := by ring
        _ ≤ (1 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
              Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2) :=
            mul_le_mul_of_nonneg_left h_cs h_div
        _ = (1 / 2) * ((2 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
              Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2)) := by ring
    have h_step2 : (1 / 2) * ((2 / (1 - ((γ t).1 ^ 2 + (γ t).2 ^ 2))) *
          Real.sqrt ((deriv (fun s => (γ s).1) t) ^ 2 + (deriv (fun s => (γ s).2) t) ^ 2)) ≤ rhs t := by
      dsimp [rhs]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h_exp_ge (mul_nonneg (div_nonneg (by norm_num) (le_of_lt h_den_pos)) h_sqrt_nn)
    exact le_trans h_step1 h_step2
  have h_int_lhs : IntervalIntegrable (fun t => (1 / 2) * deriv g t) MeasureTheory.volume 0 t₀ := by
    have h_cont_dw : ContinuousOn (fun t => (1 / 2) * derivWithin g (Set.Icc 0 t₀) t) (Set.Icc 0 t₀) :=
      continuousOn_const.mul (hg_diff.continuousOn_derivWithin (uniqueDiffOn_Icc ht₀_pos) le_rfl)
    have h_int_dw : IntervalIntegrable (fun t => (1 / 2) * derivWithin g (Set.Icc 0 t₀) t) MeasureTheory.volume 0 t₀ :=
      h_cont_dw.intervalIntegrable_of_Icc ht₀_mem.1
    refine h_int_dw.congr_ae ?_
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc 0 t₀),
      (1 / 2) * derivWithin g (Set.Icc 0 t₀) t = (1 / 2) * deriv g t
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have h_diff_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∉ ({0, t₀} : Set ℝ) := by
      rw [MeasureTheory.ae_iff]
      have h_eq : {a : ℝ | ¬a = 0 → a = t₀} = ({0, t₀} : Set ℝ) := by
        ext a
        simp [or_iff_not_imp_left]
      simpa [h_eq] using (Set.Countable.measure_zero (Set.to_countable ({0, t₀} : Set ℝ)) MeasureTheory.volume)
    filter_upwards [h_diff_ae] with t ht_not ht_uIoc
    rw [Set.uIoc_of_le ht₀_mem.1] at ht_uIoc
    have ht_Ioo : t ∈ Set.Ioo 0 t₀ := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 (fun h => ht_not (by simp [h]))⟩
    rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_Ioo) Set.Ioo_subset_Icc_self)]
  have h_int_rhsW : IntervalIntegrable rhsW MeasureTheory.volume 0 t₀ := by
    have h1_cont : ContinuousOn (derivWithin (fun s => (γ s).1) (Set.Icc 0 t₀)) (Set.Icc 0 t₀) :=
      (contDiff_fst.comp_contDiffOn hγ_Icc).continuousOn_derivWithin (uniqueDiffOn_Icc ht₀_pos) le_rfl
    have h2_cont : ContinuousOn (derivWithin (fun s => (γ s).2) (Set.Icc 0 t₀)) (Set.Icc 0 t₀) :=
      (contDiff_snd.comp_contDiffOn hγ_Icc).continuousOn_derivWithin (uniqueDiffOn_Icc ht₀_pos) le_rfl
    have h_cont_rhsW : ContinuousOn rhsW (Set.Icc 0 t₀) := by
      dsimp [rhsW]
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact (((ceRho_contDiff n).continuous.comp_continuousOn hγ_Icc.continuousOn).div_const 2).rexp
      · refine continuousOn_const.div ?_ ?_
        · exact continuousOn_const.sub (((continuous_fst.comp_continuousOn hγ_Icc.continuousOn).pow 2).add
            ((continuous_snd.comp_continuousOn hγ_Icc.continuousOn).pow 2))
        · intro t ht
          exact ne_of_gt (sub_pos.mpr (hγ_mem t (hIcc_sub ht)))
      · exact ((h1_cont.pow 2).add (h2_cont.pow 2)).sqrt
    exact h_cont_rhsW.intervalIntegrable_of_Icc ht₀_mem.1
  have h_int_rhs : IntervalIntegrable rhs MeasureTheory.volume 0 t₀ := by
    refine h_int_rhsW.congr_ae ?_
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc 0 t₀), rhsW t = rhs t
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h_ae] with t ht ht_uIoc
    rw [Set.uIoc_of_le ht₀_mem.1] at ht_uIoc
    exact (ht (Set.Ioc_subset_Icc_self ht_uIoc)).2.symm
  have h_mono : ∫ t in (0 : ℝ)..t₀, (1 / 2) * deriv g t ≤ ∫ t in (0 : ℝ)..t₀, rhs t := by
    refine intervalIntegral.integral_mono_ae_restrict ht₀_mem.1 h_int_lhs h_int_rhs ?_
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 t₀), (1 / 2) * deriv g t ≤ rhs t
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h_ae] with t ht ht_Icc
    exact (ht ht_Icc).1
  rw [intervalIntegral.integral_const_mul, h_ftc] at h_mono
  have h_L : L < (1 / 2) * (g t₀ - g 0) := by
    have : L < M := lt_of_le_of_lt (le_max_left L 0) (lt_add_one _)
    linarith
  exact lt_of_lt_of_le h_L h_mono

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472066.main) := by
  intro hmain
  obtain ⟨φ, hφ_mono, ρ_lim, h_lim_diff, _, h_conv⟩ :=
    hmain (1 / 2) 2 (by norm_num) (by norm_num) ceRho
      (fun n => (ceRho_contDiff n).contDiffOn)
      ceRho_complete
      ceRho_curvature
  have h_lim_zero : ∀ p ∈ unitDisk, ρ_lim p = 0 := by
    intro p hp
    have h0 := h_conv {p} (Set.singleton_subset_iff.mpr hp) isCompact_singleton 0
    rw [Metric.tendstoUniformlyOn_iff] at h0
    have h_tendsto_lim : Filter.Tendsto (fun k => ceRho (φ k) p) Filter.atTop (𝓝 (ρ_lim p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0 ε hε)
      refine ⟨N, fun k hk => ?_⟩
      have hk' := hN k hk p rfl
      rw [Real.dist_eq, abs_sub_comm]
      have h_eq : dist (iteratedFDeriv ℝ 0 ρ_lim p) (iteratedFDeriv ℝ 0 (ceRho (φ k)) p) =
          |ρ_lim p - ceRho (φ k) p| := by
        rw [dist_eq_norm]
        have h_norm : ‖iteratedFDeriv ℝ 0 ρ_lim p - iteratedFDeriv ℝ 0 (ceRho (φ k)) p‖ =
            |ρ_lim p - ceRho (φ k) p| := by
          apply le_antisymm
          · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
            intro m
            simp [iteratedFDeriv_zero_apply]
          · have h_apply := (iteratedFDeriv ℝ 0 ρ_lim p - iteratedFDeriv ℝ 0 (ceRho (φ k)) p).le_opNorm ![]
            simpa [iteratedFDeriv_zero_apply] using h_apply
        exact h_norm
      linarith [h_eq]
    have h_tendsto_zero : Filter.Tendsto (fun k => ceRho (φ k) p) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (10 * ε))
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      unfold ceRho
      rw [abs_mul]
      have hk_le : (k : ℝ) ≤ φ k := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hN_le : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h_pos : 0 < (φ k : ℝ) + 1 := by positivity
      have h_sin : |Real.sin (((φ k : ℝ) + 1) * p.1)| ≤ 1 := Real.abs_sin_le_one _
      have h_eq_c1 : |1 / (10 * ((φ k : ℝ) + 1) ^ 2)| = 1 / (10 * ((φ k : ℝ) + 1) ^ 2) :=
        abs_of_pos (by positivity)
      have h_bound : 1 / (10 * ((φ k : ℝ) + 1) ^ 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / (10 * ε) < (φ k : ℝ) + 1 := by linarith
        have h2 : 1 < 10 * ε * ((φ k : ℝ) + 1) := by
          rw [mul_comm, ← div_lt_iff₀ (by positivity)]
          exact h1
        have h3 : (1 : ℝ) ≤ (φ k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]
        nlinarith
      rw [h_eq_c1]
      have h_mul : 1 / (10 * ((φ k : ℝ) + 1) ^ 2) * |Real.sin (((φ k : ℝ) + 1) * p.1)| ≤
          1 / (10 * ((φ k : ℝ) + 1) ^ 2) :=
        mul_le_of_le_one_right (by positivity) h_sin
      linarith
    exact tendsto_nhds_unique h_tendsto_lim h_tendsto_zero
  have hK_sub : { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4 } ⊆ unitDisk :=
    (isCompact_closedDisk (1 / 4) (by norm_num)).2
  have hK_comp : IsCompact { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4 } :=
    (isCompact_closedDisk (1 / 4) (by norm_num)).1
  have h2 := h_conv { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4 } hK_sub hK_comp 2
  rw [Metric.tendstoUniformlyOn_iff] at h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h2 (1 / 20) (by norm_num))
  let k := max N 4
  have hk_ge : N ≤ k := le_max_left N 4
  have hk4 : 4 ≤ k := le_max_right N 4
  let n := φ k
  have hn4 : 4 ≤ n := le_trans hk4 (hφ_mono.id_le k)
  let p : ℝ × ℝ := (Real.pi / (2 * ((n : ℝ) + 1)), 0)
  have hp_K : p ∈ { p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4 } := by
    dsimp [p]
    have hn_ge : (5 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
      linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h_pos : 0 < Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
    have h_lt : Real.pi / (2 * ((n : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    nlinarith
  have hp_disk : p ∈ unitDisk := hK_sub hp_K
  have h_open_disk : IsOpen unitDisk := isOpen_lt (by fun_prop) continuous_const
  have h_ev : ρ_lim =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h_open_disk.mem_nhds hp_disk] with q hq
    exact h_lim_zero q hq
  have h_it2_zero : iteratedFDeriv ℝ 2 ρ_lim p = 0 := by
    rw [(h_ev.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  have h_dist := hN k hk_ge p hp_K
  rw [h_it2_zero, dist_zero_left] at h_dist
  have h_op : ‖iteratedFDeriv ℝ 2 (ceRho n) p ![(1, 0), (1, 0)]‖ ≤
      ‖iteratedFDeriv ℝ 2 (ceRho n) p‖ * 1 * 1 := by
    have h_le := (iteratedFDeriv ℝ 2 (ceRho n) p).le_opNorm ![(1, 0), (1, 0)]
    have h_prod : (∏ i : Fin 2, ‖(![(1, 0), (1, 0)] : Fin 2 → ℝ × ℝ) i‖) = 1 := by
      simp [Fin.prod_univ_two, Prod.norm_def]
    rw [h_prod, mul_one] at h_le
    simpa [mul_one] using h_le
  have h_val : iteratedFDeriv ℝ 2 (ceRho n) p ![(1, 0), (1, 0)] = -(1 / 10) := by
    rw [ceRho_dxx]
    have h_arg : ((n : ℝ) + 1) * (Real.pi / (2 * ((n : ℝ) + 1))) = Real.pi / 2 := by
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    dsimp [p]
    rw [h_arg, Real.sin_pi_div_two]
    ring
  rw [h_val, Real.norm_eq_abs] at h_op
  norm_num at h_op
  linarith
