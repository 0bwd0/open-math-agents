import OMAStatements.S_mo_302401
import Mathlib

open OMA.S_mo_302401 in
theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x _ hx
  have key : ∀ s > 0, ∀ y, x s ≤ y → betValue s (x s) y = 1 - (1 + s) * x s := by
    intro s _ y hy
    simp only [betValue, max_eq_left (by linarith : x s - y ≤ 0), min_eq_left hy]
    ring
  refine ⟨⟨fun h s hs => ?_, fun h s hs => ?_⟩, fun h y hy s hs => ?_⟩
  · have := h s hs
    rw [key s hs _ (hx s hs).2, checkValue] at this
    rw [eq_div_iff (by linarith)]
    linarith
  · rw [key s hs _ (hx s hs).2, checkValue, h s hs]
    have : (1 + s) ≠ 0 := by linarith
    rw [mul_div_cancel₀ _ this]
  · rw [key s hs _ ((hx s hs).2.trans hy.1), checkValue, h s hs]
    have : (1 + s) ≠ 0 := by linarith
    rw [mul_div_cancel₀ _ this]
    ring
