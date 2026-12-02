import OMAStatements.S_mo_319719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ)+1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h0 : (0 : ℚ) ≤ harmonic k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (harmonic_pos hk.ne').le
    have hs : harmonic (k + 1) = harmonic k + ((k : ℚ) + 1)⁻¹ := by
      rw [harmonic_succ]; push_cast; ring
    simp only [hs]
    push_cast
    have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hi : (0 : ℚ) < ((k : ℚ) + 1)⁻¹ := inv_pos.2 hk
    nlinarith [mul_pos (by linarith : (0:ℚ) < (k : ℚ) + 1 + 1) hi]
  refine ⟨hmono, ?_⟩
  intro c n m hn hm
  have hn' : ((n : ℚ) + 1) * harmonic n = c := by
    rw [hn]; field_simp
  have hm' : ((m : ℚ) + 1) * harmonic m = c := by
    rw [hm]; field_simp
  exact hmono.injective (hn'.trans hm'.symm)

