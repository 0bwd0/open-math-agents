import OMAStatements.S_mo_185646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ k n f s t
  classical
  constructor
  · rintro ⟨hst, hf⟩
    obtain ⟨a, ha⟩ : ∃ a, s a ≠ t a := by
      by_contra! h
      exact hst (funext h)
    refine ⟨fun i => if a = i then (s a - t a)⁻¹ else 0, fun j => sub_eq_zero.mpr (hf j), ?_⟩
    simpa [ite_mul, sub_ne_zero.mpr ha]
  · rintro ⟨u, hf, hu⟩
    refine ⟨?_, fun j => sub_eq_zero.mp (hf j)⟩
    rintro rfl
    simpa using hu
