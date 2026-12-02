import OMAStatements.S_mo_333932
import Mathlib

theorem core_259 (lo hi Y a b : ℝ) (h : lo ≤ hi) :
    max 0 (a * max lo (min hi Y) + b) =
      max (min (max 0 (a * lo + b)) (max 0 (a * hi + b)))
        (min (max (max 0 (a * lo + b)) (max 0 (a * hi + b))) (a * Y + b)) := by
  rcases le_total Y lo with hY | hY
  · have e1 : max lo (min hi Y) = lo := by
      rw [min_eq_right (hY.trans h), max_eq_left hY]
    rw [e1]
    rcases le_total 0 a with ha | ha
    · have := mul_le_mul_of_nonneg_left hY ha
      have := mul_le_mul_of_nonneg_left h ha
      simp only [max_def, min_def]; split_ifs <;> linarith
    · have := mul_le_mul_of_nonpos_left hY ha
      have := mul_le_mul_of_nonpos_left h ha
      simp only [max_def, min_def]; split_ifs <;> linarith
  rcases le_total Y hi with hY' | hY'
  · have e1 : max lo (min hi Y) = Y := by
      rw [min_eq_right hY', max_eq_right hY]
    rw [e1]
    rcases le_total 0 a with ha | ha
    · have := mul_le_mul_of_nonneg_left hY ha
      have := mul_le_mul_of_nonneg_left hY' ha
      simp only [max_def, min_def]; split_ifs <;> linarith
    · have := mul_le_mul_of_nonpos_left hY ha
      have := mul_le_mul_of_nonpos_left hY' ha
      simp only [max_def, min_def]; split_ifs <;> linarith
  · have e1 : max lo (min hi Y) = hi := by
      rw [min_eq_left hY', max_eq_right h]
    rw [e1]
    rcases le_total 0 a with ha | ha
    · have := mul_le_mul_of_nonneg_left hY' ha
      have := mul_le_mul_of_nonneg_left h ha
      simp only [max_def, min_def]; split_ifs <;> linarith
    · have := mul_le_mul_of_nonpos_left hY' ha
      have := mul_le_mul_of_nonpos_left h ha
      simp only [max_def, min_def]; split_ifs <;> linarith

open OMA.S_mo_333932 in
theorem step_259 (s : State) (p : ℝ × ℝ) (h : s.lo ≤ s.hi) (x : ℝ) :
    relu (p.1 * s.value x + p.2) = (s.step p).value x := by
  simp only [State.value, State.step, clip, relu]
  rw [core_259 s.lo s.hi (s.slope * x + s.bias) p.1 p.2 h]
  have e : p.1 * (s.slope * x + s.bias) + p.2 = p.1 * s.slope * x + (p.1 * s.bias + p.2) := by ring
  rw [e]

open OMA.S_mo_333932 in
theorem fold_259 (layers : List (ℝ × ℝ)) : ∀ (s : State) (y x : ℝ), s.lo ≤ s.hi →
    y = s.value x → layers.foldl (fun y p => relu (p.1*y+p.2)) y = (layers.foldl State.step s).value x := by
  induction layers with
  | nil => intro s y x _ hy; simpa using hy
  | cons p rest ih =>
    intro s y x hs hy
    simp only [List.foldl_cons]
    apply ih
    · simp only [State.step]; exact min_le_max
    · rw [hy, step_259 s p hs x]

theorem atan_259 (t : ℝ) (ht : 0 < t) : Real.arctan (2 * t) < 2 * Real.arctan t := by
  rcases lt_or_ge t 1 with h1 | h1
  · have hm : t * t < 1 := by nlinarith
    have := Real.arctan_add hm
    rw [show 2 * Real.arctan t = Real.arctan t + Real.arctan t by ring, this]
    apply Real.arctan_strictMono
    have hd : 0 < 1 - t * t := by linarith
    rw [lt_div_iff₀ hd]
    have := mul_pos ht (mul_pos ht ht)
    nlinarith
  · have := Real.arctan_lt_pi_div_two (2 * t)
    have h2 : Real.arctan 1 ≤ Real.arctan t := Real.arctan_strictMono.monotone h1
    rw [Real.arctan_one] at h2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_333932.main := by
  refine ⟨fun l r x layers hl hr => ?_, fun s hs => ?_⟩
  · apply fold_259 layers (OMA.S_mo_333932.initial l r) x x (hl.trans hr)
    simp only [OMA.S_mo_333932.initial, OMA.S_mo_333932.State.value, OMA.S_mo_333932.clip]
    rw [one_mul, add_zero, min_eq_right hr, max_eq_right hl]
  · simp only [OMA.S_mo_333932.oneLayerMean]
    have ht : 0 < 1 / s := by positivity
    have h := atan_259 (1 / s) ht
    have e : 2 / s = 2 * (1 / s) := by ring
    rw [zero_div, Real.arctan_zero, sub_zero]
    rw [← e] at h
    have hpi := Real.pi_pos
    have : Real.arctan (2 / s) - Real.arctan (1 / s) < Real.arctan (1 / s) := by linarith
    have := div_lt_div_of_pos_right this hpi
    linarith
