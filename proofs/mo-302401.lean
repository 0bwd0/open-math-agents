import OMAStatements.S_mo_302401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x hx0 hxs
  refine ⟨⟨fun h s hs => ?_, fun h s hs => ?_⟩, fun h y hy s hs => ?_⟩
  · have h1 := h s hs
    obtain ⟨a1, a2⟩ := hxs s hs
    simp only [OMA.S_mo_302401.betValue, OMA.S_mo_302401.checkValue] at h1
    rw [max_eq_left (by linarith), min_eq_left a2] at h1
    rw [eq_div_iff (by linarith)]
    linarith
  · obtain ⟨a1, a2⟩ := hxs s hs
    simp only [OMA.S_mo_302401.betValue, OMA.S_mo_302401.checkValue]
    rw [max_eq_left (by linarith), min_eq_left a2, h s hs]
    field_simp
    ring
  · obtain ⟨a1, a2⟩ := hxs s hs
    obtain ⟨b1, b2⟩ := hy
    simp only [OMA.S_mo_302401.betValue, OMA.S_mo_302401.checkValue]
    rw [max_eq_left (by linarith), min_eq_left (by linarith), h s hs]
    field_simp
    ring
