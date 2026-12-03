import OMAStatements.S_mo_369505
import Mathlib

open OMA.S_mo_369505 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  let g : ℤ[X] → ℤ[X] := fun p =>
    if p.natDegree = 0 then C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p _
    dsimp only [g]
    split_ifs with h0
    · right
      rw [Polynomial.leadingCoeff_C]
      positivity
    · left; rfl
  · simp [g]
  · intro p hp
    dsimp only [g]
    by_cases h0 : p.natDegree = 0
    · have hp_eq : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : 0 ≤ p.coeff 0 := by
        rcases hp with rfl | hpos
        · simp
        · rw [hp_eq, Polynomial.leadingCoeff_C] at hpos
          exact hpos.le
      have hp1_eq : p + 1 = C (p.coeff 0 + 1) := by
        rw [hp_eq, map_add, map_one]
      have hp1_deg : (p + 1).natDegree = 0 := by
        rw [hp1_eq, Polynomial.natDegree_C]
      rw [if_pos hp1_deg, if_pos h0, hp1_eq, Polynomial.coeff_C_zero]
      have htoNat : (p.coeff 0 + 1).toNat = (p.coeff 0).toNat + 1 := by omega
      rw [htoNat, pow_succ', map_mul, map_ofNat]
    · have hpos_deg : 0 < p.natDegree := Nat.pos_of_ne_zero h0
      have hp1_deg : (p + 1).natDegree = p.natDegree := by
        have hlt : (1 : ℤ[X]).natDegree < p.natDegree := by simpa using hpos_deg
        exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
      have hp1_ne : (p + 1).natDegree ≠ 0 := by omega
      rw [if_neg hp1_ne, if_neg h0, mul_zero]
