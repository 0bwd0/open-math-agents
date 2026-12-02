import OMAStatements.S_mo_142323
import Mathlib

open MeasureTheory OMA.S_mo_142323

private lemma W1_dirac_dirac (a b : ℝ) :
    W1 (Measure.dirac a) (Measure.dirac b) = dist a b := by
  unfold W1
  apply le_antisymm
  · apply csSup_le
    · refine ⟨|a - b|, id, LipschitzWith.id, ?_⟩
      simp [integral_dirac]
    · rintro r ⟨g, hg, rfl⟩
      rw [integral_dirac, integral_dirac]
      simpa [Real.dist_eq] using hg.dist_le_mul a b
  · apply le_csSup
    · refine ⟨dist a b, ?_⟩
      rintro r ⟨g, hg, rfl⟩
      rw [integral_dirac, integral_dirac]
      simpa [Real.dist_eq] using hg.dist_le_mul a b
    · refine ⟨id, LipschitzWith.id, ?_⟩
      rw [integral_dirac, integral_dirac]
      simp [Real.dist_eq]

theorem OMA.solution : type_of% @OMA.S_mo_142323.main := by
  intro M κ hM hκ0 hκ1
  let ε : ℝ := (1 - κ) * M / 2
  have hε : 0 < ε := by positivity
  let f : ℝ → ℝ := fun x => if x = ε then ε else 0
  let m : ℝ → Measure ℝ := fun x => Measure.dirac (f x)
  refine ⟨m, fun x => inferInstanceAs (IsProbabilityMeasure (Measure.dirac (f x))), ?_,
    Measure.dirac 0, Measure.dirac ε, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hpos : 0 < dist x y := lt_of_lt_of_le hM hxy
    have hW : W1 (m x) (m y) ≤ ε := by
      simp only [m, W1_dirac_dirac, f]
      split_ifs <;> simp [Real.dist_eq, abs_of_pos hε, le_of_lt hε]
    have hdiv : W1 (m x) (m y) / dist x y ≤ 1 - κ := by
      rw [div_le_iff₀ hpos]
      calc
        W1 (m x) (m y) ≤ ε := hW
        _ = (1 - κ) * M / 2 := rfl
        _ ≤ (1 - κ) * M := by nlinarith
        _ ≤ (1 - κ) * dist x y := by nlinarith
    linarith
  · intro A _
    rw [lintegral_dirac]
    have hf0 : f 0 = 0 := by simp [f, hε.ne]
    simp [m, hf0]
  · intro A _
    rw [lintegral_dirac]
    have hfε : f ε = ε := by simp [f]
    simp [m, hfε]
  · intro heq
    have h0 : (Measure.dirac (0 : ℝ)) {0} = (Measure.dirac ε) {0} := by rw [heq]
    simp [Set.mem_singleton_iff, hε.ne'] at h0
  · rw [W1_dirac_dirac]
    simpa [Real.dist_eq, abs_of_pos hε] using hε
