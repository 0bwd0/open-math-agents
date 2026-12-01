import OMAStatements.S_mo_69590
import Mathlib

open MeasureTheory OMA.S_mo_69590

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69590.main) := by
  intro h
  obtain ⟨ν, hac, f, g, hf, _, _, _⟩ := h ℝ (Measure.dirac 0)
  have hz : ν {f 0} = 0 := hac (measure_singleton (f 0))
  rw [← hf.map_eq, Measure.map_dirac' hf.measurable 0] at hz
  simpa using hz
