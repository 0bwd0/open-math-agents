import OMAStatements.S_mo_319719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hm : StrictMono (fun k : ℕ => ((k : ℚ)+1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h0 : (0:ℚ) ≤ harmonic k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (harmonic_pos (by omega)).le
    have hk : (0:ℚ) < (k:ℚ)+1 := by positivity
    simp only [harmonic_succ, Nat.cast_succ]
    have : ((k:ℚ)+1+1) * (harmonic k + ((k:ℚ)+1)⁻¹) - ((k:ℚ)+1) * harmonic k
        = harmonic k + ((k:ℚ)+1+1)/((k:ℚ)+1) := by
      field_simp; ring
    have h2 : 0 < ((k:ℚ)+1+1)/((k:ℚ)+1) := by positivity
    linarith
  refine ⟨hm, ?_⟩
  intro c n m hn hm'
  have e1 : c = ((n:ℚ)+1) * harmonic n := by
    rw [hn]; field_simp
  have e2 : c = ((m:ℚ)+1) * harmonic m := by
    rw [hm']; field_simp
  exact hm.injective (e1.symm.trans e2)
