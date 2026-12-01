import OMAStatements.S_mo_35005
import Mathlib

open OMA.S_mo_35005

private lemma step (m : ℕ) : backward (coeffs (m+1)) =
    ((5/2)*(backward (coeffs m)).1 - (backward (coeffs m)).2,
      (backward (coeffs m)).1) := by
  simp [backward, coeffs, List.replicate_succ]

private lemma inv' (m : ℕ) : (backward (coeffs m)).1 / 2 - (backward (coeffs m)).2 = F (m+1) := by
  induction m with
  | zero => norm_num [backward, coeffs, F]
  | succ m ih =>
    rw [step]
    simp only [F, pow_succ] at ih ⊢
    linarith

private lemma large (m : ℕ) : (m:ℝ)+1 ≤ (backward (coeffs m)).1 := by
  induction m with
  | zero => norm_num [backward, coeffs]
  | succ m ih =>
    rw [step]
    have h := inv' m
    have hp : 0 < F (m+1) := by unfold F; positivity
    push_cast
    have hm : 0 ≤ (m:ℝ) := by positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    constructor <;> simp only [F,G,pow_succ] <;> ring
  · intro m
    simpa [output,F,div_eq_mul_inv] using inv' m
  · intro u hu _ K hK
    obtain ⟨m, hm⟩ := exists_nat_gt (2*K/u)
    have hm' := (div_lt_iff₀ hu).mp hm
    have hp := large m
    have he : output m u - F (m+1) = u*(backward (coeffs m)).1/2 := by
      rw [← inv' m]
      simp [output,F]
      ring
    have hf : |F (m+1)| ≤ 1 := by
      rw [F, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨m, ?_, ?_⟩
    · by_contra! hz
      have : m = 0 := by omega
      subst m
      norm_num at hm'
      linarith
    · rw [he]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf hK.le)
      apply lt_of_lt_of_le _ (le_abs_self _)
      nlinarith [mul_le_mul_of_nonneg_left hp hu.le]
