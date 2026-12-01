import OMAStatements.S_mo_319399
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  intro l hl h hh
  let t : ℝ → ℝ := fun s => min 1 (max 0 (s-1))
  let a : ℝ → ℝ := fun s => t s * h (max 2 s)
  let b : ℝ → ℝ := fun s => 1 - t s
  have ht : Continuous t := by unfold t; fun_prop
  have ha : ContinuousOn a (Icc 0 4) := by
    apply ht.continuousOn.mul
    have hc : ContinuousOn (fun s : ℝ => max 2 s) (Icc 0 4) :=
      (continuous_const.max continuous_id).continuousOn
    apply hh.comp hc
    intro s hs
    exact ⟨le_max_left _ _, max_le (by norm_num) hs.2⟩
  have hb : Continuous b := continuous_const.sub ht
  let A := ∫ s in Icc (0 : ℝ) 4, a s
  let B := ∫ s in Icc (0 : ℝ) 4, b s
  have hB : 0 ≤ B := integral_nonneg (fun s => sub_nonneg.mpr (min_le_left _ _))
  have hd : 0 < 1 + l * B := by positivity
  let c := -(l * A) / (1 + l * B)
  refine ⟨fun s => a s + c * b s, ha.add (continuousOn_const.mul hb.continuousOn), ?_, ?_⟩
  · intro s hs
    have h2 := hs.1
    have ht1 : t s = 1 := min_eq_left (le_trans (by linarith : 1 ≤ s-1) (le_max_right _ _))
    simp [a, b, ht1, max_eq_right h2]
  · intro x hx
    have ht0 : t x = 0 := by simp [t, max_eq_left (by linarith [hx.2] : x-1 ≤ 0)]
    have hi : (∫ s in Icc (0 : ℝ) 4, a s + c * b s) = A + c * B := by
      rw [integral_add (ha.integrableOn_compact isCompact_Icc) ((hb.continuousOn.integrableOn_compact isCompact_Icc).const_mul c), integral_const_mul]
    simp only [one_mul, hi, a, b, ht0, zero_mul, sub_zero, mul_one, zero_add]
    dsimp only [c]
    field_simp [ne_of_gt hd]
    <;> ring
