import OMAStatements.S_mo_364052

open MeasureTheory Set

private lemma det_ortho_eq_one_or_neg_one {n : ℕ} (U : OMA.S_mo_364052.Ortho n) :
    U.val.det = 1 ∨ U.val.det = -1 := by
  have hsq : U.val.det ^ 2 = 1 := by
    have hmul : Matrix.transpose U.val * U.val = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (OMA.S_mo_364052.Idx n) ℝ).mp U.2
    have hdet := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  exact sq_eq_one_iff.mp hsq

private lemma ortho_entry_norm_le_one {n : ℕ} (U : OMA.S_mo_364052.Ortho n)
    (a b : OMA.S_mo_364052.Idx n) : ‖U.val a b‖ ≤ 1 := by
  have hmul : Matrix.transpose U.val * U.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (OMA.S_mo_364052.Idx n) ℝ).mp U.2
  have hbb := congr_fun (congr_fun hmul b) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hbb
  have hle : U.val a b * U.val a b ≤ ∑ x : OMA.S_mo_364052.Idx n, U.val x b * U.val x b :=
    Finset.single_le_sum (fun x _ => mul_self_nonneg (U.val x b)) (Finset.mem_univ a)
  rw [hbb, ← sq] at hle
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact hle

private lemma continuous_ortho_entry {n : ℕ} (a b : OMA.S_mo_364052.Idx n) :
    Continuous (fun U : OMA.S_mo_364052.Ortho n => U.val a b) :=
  (continuous_apply_apply a b).comp continuous_subtype_val

theorem OMA.solution : type_of% @OMA.S_mo_364052.main := by
  intro n μ _ _ k i j
  have hcont_det : Continuous (fun U : OMA.S_mo_364052.Ortho n => U.val.det) := by
    rw [show (fun U : OMA.S_mo_364052.Ortho n => U.val.det) = Matrix.det ∘ Subtype.val by rfl]
    exact Continuous.matrix_det continuous_subtype_val
  have hmeas_pos : MeasurableSet (OMA.S_mo_364052.positive n) :=
    (isClosed_singleton.preimage hcont_det).measurableSet
  let R_mat : Matrix (OMA.S_mo_364052.Idx n) (OMA.S_mo_364052.Idx n) ℝ :=
    Matrix.diagonal (fun a => if a = 0 then (-1 : ℝ) else 1)
  have hR_ortho : R_mat ∈ Matrix.orthogonalGroup (OMA.S_mo_364052.Idx n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    dsimp only [R_mat]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = 0 <;> simp [ha]
    · simp [hab]
  let R : OMA.S_mo_364052.Ortho n := ⟨R_mat, hR_ortho⟩
  have hR_det : R.val.det = -1 := by
    simp only [R, R_mat, Matrix.det_diagonal]
    rw [Finset.prod_eq_single (0 : OMA.S_mo_364052.Idx n)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hpre : (fun U => R * U) ⁻¹' OMA.S_mo_364052.positive n =
      (OMA.S_mo_364052.positive n)ᶜ := by
    ext U
    simp only [mem_preimage, mem_compl_iff, OMA.S_mo_364052.positive, mem_ofPred_eq,
      Submonoid.coe_mul, Matrix.det_mul, hR_det, neg_one_mul]
    rcases det_ortho_eq_one_or_neg_one U with h | h <;> simp [h] <;> norm_num
  have hmeas_eq : μ (OMA.S_mo_364052.positive n)ᶜ = μ (OMA.S_mo_364052.positive n) := by
    rw [← hpre, MeasureTheory.measure_preimage_mul]
  have hsum_meas : μ (OMA.S_mo_364052.positive n) + μ (OMA.S_mo_364052.positive n)ᶜ = 1 := by
    rw [measure_add_measure_compl hmeas_pos, measure_univ]
  have hreal_pos : μ.real (OMA.S_mo_364052.positive n) = 1 / 2 := by
    have h1 : μ (OMA.S_mo_364052.positive n) + μ (OMA.S_mo_364052.positive n) = 1 := by
      rwa [hmeas_eq] at hsum_meas
    have hreal : μ.real (OMA.S_mo_364052.positive n) +
        μ.real (OMA.S_mo_364052.positive n) = 1 := by
      have hfin : μ (OMA.S_mo_364052.positive n) ≠ ⊤ := measure_ne_top μ _
      simp only [Measure.real]
      rw [← ENNReal.toReal_add hfin hfin, h1, ENNReal.toReal_one]
    linarith
  have hcont_mono : Continuous (OMA.S_mo_364052.monomial i j) := by
    unfold OMA.S_mo_364052.monomial
    exact continuous_finsetProd _ (fun l _ => continuous_ortho_entry (i l) (j l))
  have hnorm_mono : ∀ U : OMA.S_mo_364052.Ortho n, ‖OMA.S_mo_364052.monomial i j U‖ ≤ 1 := by
    intro U
    unfold OMA.S_mo_364052.monomial
    rw [norm_prod]
    exact Finset.prod_le_one (fun l _ => norm_nonneg _) (fun l _ => ortho_entry_norm_le_one U _ _)
  have hint_mono : Integrable (OMA.S_mo_364052.monomial i j) μ :=
    Integrable.of_bound hcont_mono.aestronglyMeasurable 1 (Filter.Eventually.of_forall hnorm_mono)
  have hint_term : ∀ σ : Equiv.Perm (OMA.S_mo_364052.Idx n),
      Integrable (fun U : OMA.S_mo_364052.Ortho n =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (OMA.S_mo_364052.monomial i j U * (∏ a, U.val (σ a) a))) μ := by
    intro σ
    have hc : Continuous (fun U : OMA.S_mo_364052.Ortho n =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (OMA.S_mo_364052.monomial i j U * (∏ a, U.val (σ a) a))) :=
      continuous_const.mul (hcont_mono.mul
        (continuous_finsetProd _ (fun a _ => continuous_ortho_entry (σ a) a)))
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul, norm_mul, norm_prod]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod : ∏ a : OMA.S_mo_364052.Idx n, ‖U.val (σ a) a‖ ≤ 1 :=
      Finset.prod_le_one (fun a _ => norm_nonneg _) (fun a _ => ortho_entry_norm_le_one U _ _)
    rw [hsign, one_mul]
    exact mul_le_one₀ (hnorm_mono U) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hprod
  have hnorm_det : ∀ U : OMA.S_mo_364052.Ortho n, ‖U.val.det‖ ≤ 1 := fun U => by
    rcases det_ortho_eq_one_or_neg_one U with h | h <;> simp [h]
  have hint_prod_det : Integrable (fun U : OMA.S_mo_364052.Ortho n =>
      OMA.S_mo_364052.monomial i j U * U.val.det) μ := by
    refine Integrable.of_bound (hcont_mono.mul hcont_det).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    exact mul_le_one₀ (hnorm_mono U) (norm_nonneg _) (hnorm_det U)
  have hint_det : Integrable (fun U : OMA.S_mo_364052.Ortho n =>
      OMA.S_mo_364052.monomial i j U * (1 + U.val.det)) μ := by
    refine Integrable.of_bound (hcont_mono.mul (continuous_const.add hcont_det)).aestronglyMeasurable
      2 (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    have h2 : ‖1 + U.val.det‖ ≤ 2 := by
      calc ‖1 + U.val.det‖ ≤ ‖(1 : ℝ)‖ + ‖U.val.det‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add (by norm_num) (hnorm_det U)
        _ = 2 := by norm_num
    calc ‖OMA.S_mo_364052.monomial i j U‖ * ‖1 + U.val.det‖ ≤ 1 * 2 :=
          mul_le_mul (hnorm_mono U) h2 (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hrhs_eq : (∫ U, OMA.S_mo_364052.monomial i j U ∂μ) +
      ∑ σ : Equiv.Perm (OMA.S_mo_364052.Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∫ U : OMA.S_mo_364052.Ortho n, OMA.S_mo_364052.monomial i j U * (∏ a, U.val (σ a) a) ∂μ =
      ∫ U : OMA.S_mo_364052.Ortho n, OMA.S_mo_364052.monomial i j U * (1 + U.val.det) ∂μ := by
    have hsum_int : ∑ σ : Equiv.Perm (OMA.S_mo_364052.Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∫ U : OMA.S_mo_364052.Ortho n, OMA.S_mo_364052.monomial i j U * (∏ a, U.val (σ a) a) ∂μ =
        ∫ U : OMA.S_mo_364052.Ortho n, OMA.S_mo_364052.monomial i j U * U.val.det ∂μ := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun σ _ => hint_term σ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [Matrix.det_apply']
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hsum_int, ← integral_add hint_mono hint_prod_det]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    ring
  have hsplit : ∫ U : OMA.S_mo_364052.Ortho n,
      OMA.S_mo_364052.monomial i j U * (1 + U.val.det) ∂μ =
      2 * ∫ U in OMA.S_mo_364052.positive n, OMA.S_mo_364052.monomial i j U ∂μ := by
    rw [← integral_add_compl hmeas_pos hint_det]
    have h1 : ∫ U in OMA.S_mo_364052.positive n,
        OMA.S_mo_364052.monomial i j U * (1 + U.val.det) ∂μ =
        2 * ∫ U in OMA.S_mo_364052.positive n, OMA.S_mo_364052.monomial i j U ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hmeas_pos fun U hU => ?_
      simp only [OMA.S_mo_364052.positive, mem_ofPred_eq] at hU
      rw [hU]
      ring
    have h2 : ∫ U in (OMA.S_mo_364052.positive n)ᶜ,
        OMA.S_mo_364052.monomial i j U * (1 + U.val.det) ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun U hU => ?_
      simp only [mem_compl_iff, OMA.S_mo_364052.positive, mem_ofPred_eq] at hU
      have hneg : U.val.det = -1 := (det_ortho_eq_one_or_neg_one U).resolve_left hU
      rw [hneg]
      ring
    rw [h1, h2, add_zero]
  rw [hrhs_eq, hsplit, hreal_pos]
  ring
