import OMAStatements.S_mo_336242
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_336242.main := by
  intro d α hα hne f hf P Q hP hQ hPe hQe
  set G := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
  have hemb : MeasurableEmbedding f := hf.measurableEmbedding f.injective
  have hα0 : 0 ≤ α := hα.1
  have hα1 : 0 ≤ 1 - α := by linarith [hα.2]
  have eqn : ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ →
      ENNReal.ofReal (1 - α) • μ + ENNReal.ofReal α • Measure.map f μ = G →
      ∀ A, MeasurableSet A → (1 - α) * μ.real A + α * μ.real (f ⁻¹' A) = G.real A := by
    intro μ hμ he A hA
    have := congrArg (fun ν : Measure (Fin d → ℝ) => (ν A).toReal) he
    simp only [Measure.add_apply, Measure.smul_apply, Measure.map_apply hf hA, smul_eq_mul] at this
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα1, ENNReal.toReal_ofReal hα0] at this
    simpa [measureReal_def] using this
  set δ : Set (Fin d → ℝ) → ℝ := fun A => P.real A - Q.real A with hδ
  have key : ∀ A, MeasurableSet A → (1 - α) * δ A + α * δ (f ⁻¹' A) = 0 := by
    intro A hA
    have h1 := eqn P hP hPe A hA
    have h2 := eqn Q hQ hQe A hA
    simp only [hδ]; linarith
  have bnd : ∀ A, |δ A| ≤ 1 := by
    intro A
    have a1 : P.real A ≤ 1 := by
      simp only [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have a2 : Q.real A ≤ 1 := by
      simp only [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have b1 : 0 ≤ P.real A := measureReal_nonneg
    have b2 : 0 ≤ Q.real A := measureReal_nonneg
    rw [abs_le]; constructor <;> simp only [hδ] <;> linarith
  set T : Set ℝ := {x | ∃ A, MeasurableSet A ∧ x = |δ A|}
  have hTb : BddAbove T := ⟨1, by rintro x ⟨A, -, rfl⟩; exact bnd A⟩
  have hTn : T.Nonempty := ⟨_, ∅, MeasurableSet.empty, rfl⟩
  set s := sSup T
  have hle : ∀ A, MeasurableSet A → |δ A| ≤ s := fun A hA => le_csSup hTb ⟨A, hA, rfl⟩
  have s0 : 0 ≤ s := le_trans (abs_nonneg _) (hle ∅ MeasurableSet.empty)
  have hs : s ≤ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hpos : 0 < 1 - α := by linarith
      have : s ≤ α * s / (1 - α) := by
        apply csSup_le hTn
        rintro x ⟨A, hA, rfl⟩
        rw [le_div_iff₀ hpos]
        have e := key A hA
        have : |(1 - α) * δ A| = |α * δ (f ⁻¹' A)| := by
          rw [show (1 - α) * δ A = -(α * δ (f ⁻¹' A)) by linarith, abs_neg]
        rw [abs_mul, abs_mul, abs_of_nonneg hα1, abs_of_nonneg hα0] at this
        rw [mul_comm, this]
        exact mul_le_mul_of_nonneg_left (hle _ (hf hA)) hα0
      rw [le_div_iff₀ hpos] at this
      nlinarith
    · have hpos : 0 < α := by linarith
      have : s ≤ (1 - α) * s / α := by
        apply csSup_le hTn
        rintro x ⟨B, hB, rfl⟩
        rw [le_div_iff₀ hpos]
        have hA : MeasurableSet (f '' B) := hemb.measurableSet_image.mpr hB
        have e := key _ hA
        rw [Set.preimage_image_eq _ f.injective] at e
        have : |α * δ B| = |(1 - α) * δ (f '' B)| := by
          rw [show α * δ B = -((1 - α) * δ (f '' B)) by linarith, abs_neg]
        rw [abs_mul, abs_mul, abs_of_nonneg hα1, abs_of_nonneg hα0] at this
        rw [mul_comm, this]
        exact mul_le_mul_of_nonneg_left (hle _ hA) hα1
      rw [le_div_iff₀ hpos] at this
      nlinarith
  apply Measure.ext
  intro A hA
  have h0 : δ A = 0 := by have := hle A hA; have := abs_nonneg (δ A); rw [← abs_eq_zero]; linarith
  have : P.real A = Q.real A := by simp only [hδ] at h0; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp this
