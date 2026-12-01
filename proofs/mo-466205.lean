import OMAStatements.S_mo_466205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (fun n : ℤ => (n : ℝ)), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
    have hmn : m ≠ n := fun he => h (congrArg (fun z : ℤ => (z : ℝ)) he)
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hi : m + 1 ≤ n := by omega
      have hr : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hi : n + 1 ≤ m := by omega
      have hr : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro x
    let n : ℤ := ⌊x + (1/2 : ℝ)⌋
    refine ⟨(n : ℝ), ⟨n, rfl⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h := Int.floor_le (x + (1/2 : ℝ))
      change (n : ℝ) ≤ x + 1/2 at h
      linarith
    · have h := Int.lt_floor_add_one (x + (1/2 : ℝ))
      change x + 1/2 < (n : ℝ) + 1 at h
      linarith