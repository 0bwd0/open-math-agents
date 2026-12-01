import OMAStatements.S_mo_363557
import Mathlib

open OMA.S_mo_363557

theorem OMA.solution : type_of% @OMA.S_mo_363557.main := by
  intro p hp k _ _ _
  let w : WittVector p k := WittVector.mk p (fun n => if n = 1 then 1 else 0)
  have hw : w ≠ 0 := by
    intro h
    have hh := congrArg (fun a : WittVector p k => a.coeff 1) h
    simpa [w] using hh
  have hred : WittVector.constantCoeff w = 0 := by
    simp [w]
  refine ⟨⟨0, 0, by simp⟩, ⟨PowerSeries.X, 0, by simp⟩, ⟨0, w, by simp⟩, ?_, ?_, ?_⟩
  · simp [Point.map]
  · simp [Point.map, hred]
  · rintro ⟨D, hB, hC⟩
    rcases mul_eq_zero.mp D.rel with hx | hy
    · have h := congrArg Point.x hB
      change PowerSeries.map WittVector.constantCoeff D.x = PowerSeries.X at h
      rw [hx, map_zero] at h
      exact PowerSeries.X_ne_zero h.symm
    · have h := congrArg Point.y hC
      change PowerSeries.constantCoeff D.y = w at h
      rw [hy, map_zero] at h
      exact hw h.symm
