import OMAStatements.S_mo_369180
import Mathlib

noncomputable def OMA.tent258 (ε : ℝ) (y : ℝ) : ℝ := max 0 (ε - |y - ε|) - max 0 (ε - |y + ε|)

theorem OMA.tent258_cont (ε : ℝ) : Continuous (OMA.tent258 ε) := by
  unfold OMA.tent258; fun_prop

theorem OMA.tent258_supp (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (OMA.tent258 ε) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -2 * ε) (b := 2 * ε))
  intro x hx
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  unfold OMA.tent258
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

noncomputable def OMA.H258 (ε : ℝ) (hε : 0 < ε) : ZeroAtInftyContinuousMap ℝ ℝ where
  toFun := OMA.tent258 ε
  continuous_toFun := OMA.tent258_cont ε
  zero_at_infty' := HasCompactSupport.is_zero_at_infty (OMA.tent258_supp ε hε)

theorem OMA.H258_apply (ε : ℝ) (hε : 0 < ε) (y : ℝ) : OMA.H258 ε hε y = OMA.tent258 ε y := rfl

theorem OMA.tent258_bound (ε : ℝ) (hε : 0 < ε) (y : ℝ) : |OMA.tent258 ε y| ≤ ε := by
  unfold OMA.tent258
  have h1 : 0 ≤ max 0 (ε - |y - ε|) := le_max_left _ _
  have h2 : max 0 (ε - |y - ε|) ≤ ε :=
    max_le hε.le (by have := abs_nonneg (y - ε); linarith)
  have h3 : 0 ≤ max 0 (ε - |y + ε|) := le_max_left _ _
  have h4 : max 0 (ε - |y + ε|) ≤ ε :=
    max_le hε.le (by have := abs_nonneg (y + ε); linarith)
  rw [abs_le]; constructor <;> linarith

theorem OMA.H258_norm (ε : ℝ) (hε : 0 < ε) : ‖OMA.H258 ε hε‖ ≤ ε := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hε.le]
  intro y
  exact OMA.tent258_bound ε hε y

theorem OMA.tent258_pos (ε : ℝ) (hε : 0 < ε) : OMA.tent258 ε ε = ε := by
  unfold OMA.tent258
  rw [sub_self, abs_zero, abs_of_pos (by linarith), max_eq_right (by linarith),
    max_eq_left (by linarith)]; ring

theorem OMA.tent258_neg (ε : ℝ) (hε : 0 < ε) : OMA.tent258 ε (-ε) = -ε := by
  unfold OMA.tent258
  rw [neg_add_cancel, abs_zero, abs_of_neg (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith)]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369180.main) := by
  intro hmain
  have hd := hmain 0 (by
    have : ((0 : ZeroAtInftyContinuousMap ℝ ℝ) : ℝ → ℝ) = fun _ => 0 := rfl
    rw [this]; exact contDiff_const)
  obtain ⟨L, hL⟩ := hd
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL
  have hev := hL.def (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  set h := OMA.H258 ε hε
  have hn : ‖h‖ ≤ ε := OMA.H258_norm ε hε
  have hA := hball (y := h) (by rw [dist_zero_right]; linarith)
  have hB := hball (y := -h) (by rw [dist_zero_right, norm_neg]; linarith)
  simp only [zero_add, norm_neg, map_neg] at hA hB
  set A := OMA.S_mo_369180.T h - OMA.S_mo_369180.T 0 - L h
  set B := OMA.S_mo_369180.T (-h) - OMA.S_mo_369180.T 0 - -L h
  have hAB : ‖A + B‖ ≤ ε / 2 := by
    calc ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
      _ ≤ 1 / 4 * ‖h‖ + 1 / 4 * ‖h‖ := add_le_add hA hB
      _ ≤ ε / 2 := by linarith
  have hval : (A + B) ε = 2 * ε := by
    have e1 : ∀ g : ZeroAtInftyContinuousMap ℝ ℝ, ∀ x, OMA.S_mo_369180.T g x = g (g x) :=
      fun g x => rfl
    have hp : h ε = ε := OMA.tent258_pos ε hε
    have hm : h (-ε) = -ε := OMA.tent258_neg ε hε
    simp only [A, B, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.neg_apply, e1, ZeroAtInftyContinuousMap.neg_apply,
      ZeroAtInftyContinuousMap.zero_apply, hp, hm]
    ring
  have := BoundedContinuousFunction.norm_coe_le_norm (A + B) ε
  rw [hval, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
  linarith
