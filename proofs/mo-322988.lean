import OMAStatements.S_mo_322988
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ X _ _ h i j k l hd
    have key : ∀ (t : ℤ) (i j : Fin 3), covariance (X (t + (i.val:ℤ))) (X (t + (j.val:ℤ))) μ
        = covariance (X (0 + (i.val:ℤ))) (X (0 + (j.val:ℤ))) μ :=
      fun t i j => congrFun (congrFun (h t) i) j
    have aux : ∀ i j k l : Fin 3, (i.val:ℤ) ≤ k.val → (i.val:ℤ) - j.val = (k.val:ℤ) - l.val →
        covariance (X (0 + (i.val:ℤ))) (X (0 + (j.val:ℤ))) μ
          = covariance (X (0 + (k.val:ℤ))) (X (0 + (l.val:ℤ))) μ := by
      intro i j k l hle he
      rw [← key ((k.val:ℤ) - i.val) i j]
      have e1 : (k.val:ℤ) - i.val + i.val = 0 + k.val := by ring
      have e2 : (k.val:ℤ) - i.val + j.val = 0 + l.val := by omega
      rw [e1, e2]
    show covariance (X (0 + (i.val:ℤ))) (X (0 + (j.val:ℤ))) μ
          = covariance (X (0 + (k.val:ℤ))) (X (0 + (l.val:ℤ))) μ
    rcases le_total (i.val:ℤ) k.val with hle | hle
    · exact aux i j k l hle hd
    · exact (aux k l i j hle hd.symm).symm
  · let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)
    have hP : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem,
        Set.mem_univ, smul_eq_mul]
      rw [← two_mul, mul_one, ENNReal.inv_mul_cancel] <;> norm_num
    have hI : ∀ f : Bool → ℝ, ∫ x, f x ∂μ = (f true + f false) / 2 := by
      intro f
      simp only [μ]
      rw [integral_smul_measure, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_dirac, integral_dirac]
      simp [ENNReal.toReal_inv]
      ring
    let Z : Bool → ℝ := fun b => if b then 1 else -1
    let X : ℤ → Bool → ℝ := fun t => if t = 2 then -Z else Z
    have hcov : ∀ s t : ℤ, covariance (X s) (X t) μ =
        ((X s true) * (X t true) + (X s false) * (X t false)) / 2 := by
      intro s t
      unfold covariance
      rw [hI, hI (X s), hI (X t)]
      simp only [X, Z]
      split_ifs <;> simp
    refine ⟨Bool, inferInstance, μ, X, 1, hP, one_pos, ?_, ?_⟩
    · intro t
      refine ⟨MemLp.of_discrete, ?_, ?_⟩
      · rw [hcov]; simp only [X, Z]; split_ifs <;> norm_num
      · have hZ : μ.map (-Z) = μ.map Z := by
          simp only [μ]
          rw [Measure.map_smul, Measure.map_smul, Measure.map_add _ _ (measurable_of_finite _),
            Measure.map_add _ _ (measurable_of_finite _),
            Measure.map_dirac' (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _),
            Measure.map_dirac' (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _)]
          simp only [Z, Pi.neg_apply]
          norm_num
          rw [add_comm]
        simp only [X]
        split_ifs <;> simp [hZ]
    · intro hT
      have h := hT 0 1 1 2 (by norm_num)
      simp only [OMA.S_mo_322988.windowCovariance] at h
      rw [hcov, hcov] at h
      simp [X, Z] at h
      norm_num at h
