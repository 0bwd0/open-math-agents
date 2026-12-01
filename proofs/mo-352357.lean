import OMAStatements.S_mo_352357
import Mathlib

open OMA.S_mo_352357

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R inst hns
  constructor
  · intro h a
    obtain ⟨e, he, hEq⟩ := h a
    refine ⟨e, he, ?_⟩
    rw [hEq]
    exact ⟨Set.Subset.rfl, fun x hx hn => ⟨1, by simpa using hn, by simpa using hx⟩⟩
  · intro h a
    obtain ⟨e, he, hsub, hess⟩ := h a
    have hz : a * e = 0 := by
      apply hns
      refine ⟨Set.subset_univ _, ?_⟩
      intro y _ hy
      by_cases hzero : e * y = 0
      · refine ⟨1, by simpa using hy, ?_⟩
        change a * e * (y * 1) = 0
        simp [mul_assoc, hzero]
      · obtain ⟨r, hr, ham⟩ := hess (e * y) ⟨y, rfl⟩ hzero
        refine ⟨r, ?_, ?_⟩
        · intro hzr
          exact hr (by rw [mul_assoc, hzr, mul_zero])
        · change a * ((e * y) * r) = 0 at ham
          change (a * e) * (y * r) = 0
          simpa only [mul_assoc] using ham
    refine ⟨e, he, Set.Subset.antisymm hsub ?_⟩
    rintro x ⟨r, rfl⟩
    change a * (e * r) = 0
    rw [← mul_assoc, hz, zero_mul]
