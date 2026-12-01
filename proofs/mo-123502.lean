import OMAStatements.S_mo_123502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123502.main := by
  intro k B hB a d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    intro hd H
    have hk : 0 < k := Nat.zero_lt_of_lt (H 0 (Nat.zero_le _) 0)
    have hB2 : 2 ≤ B := by omega
    have hB0 : 0 < B := by omega
    by_cases hdiv : B ∣ d
    · obtain ⟨q, hq⟩ := hdiv
      have hq0 : 0 < q := by
        apply Nat.pos_of_ne_zero
        intro he
        simp [he] at hq
        omega
      have hqd : q < d := by
        have h := Nat.mul_lt_mul_of_pos_right (by omega : 1 < B) hq0
        simpa [← hq] using h
      apply ih q hqd (a / B) hq0
      intro i hi j
      have he : (a + i * d) / B = a / B + i * q := by
        rw [hq, show i * (B * q) = (i * q) * B by ring, Nat.add_mul_div_right _ _ hB0]
      have h := H i hi (j + 1)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, he] at h
      exact h
    let r (i : ℕ) : ℤ := ((a + i * d) % B : ℕ)
    have hval (i : ℕ) (hi : i ≤ k) : 0 ≤ r i ∧ r i < (k : ℤ) := by
      refine ⟨Int.natCast_nonneg _, ?_⟩
      change (↑((a + i * d) % B) : ℤ) < (k : ℤ)
      exact_mod_cast (show (a + i * d) % B < k by simpa using H i hi 0)
    have hc (i : ℕ) : r i ≡ (a : ℤ) + (i : ℤ) * (d : ℤ) [ZMOD (B : ℤ)] := by
      unfold Int.ModEq r
      push_cast
      rw [Int.emod_emod]
    have hstep (i : ℕ) : r (i + 1) - r i ≡ (d : ℤ) [ZMOD (B : ℤ)] := by
      convert (hc (i + 1)).sub (hc i) using 1
      push_cast
      ring
    let Δ := r 1 - r 0
    have hΔ : Δ ≠ 0 := by
      intro hz
      have h := (hstep 0).symm
      change (d : ℤ) ≡ Δ [ZMOD (B : ℤ)] at h
      rw [hz, Int.modEq_zero_iff_dvd] at h
      exact hdiv (by exact_mod_cast h)
    have hB' : (2 : ℤ) * k ≤ B := by exact_mod_cast hB
    have hh (i : ℕ) (hi : i < k) : r (i + 1) - r i = Δ := by
      have hdvd := ((hstep i).trans (hstep 0).symm).dvd
      change (B : ℤ) ∣ Δ - (r (i + 1) - r i) at hdvd
      have hsmall : (Δ - (r (i + 1) - r i)).natAbs < B := by
        have h₀ := hval 0 (Nat.zero_le _)
        have h₁ := hval 1 (by omega)
        have h₂ := hval i hi.le
        have h₃ := hval (i + 1) hi
        exact_mod_cast (show ((Δ - (r (i + 1) - r i)).natAbs : ℤ) < B by
          rw [Int.natCast_natAbs]
          apply abs_lt.mpr
          dsimp [Δ]
          omega)
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hsmall)
      omega
    have halign (i : ℕ) (hi : i ≤ k) : r i = r 0 + (i : ℤ) * Δ := by
      induction i with
      | zero => simp
      | succ i ih =>
        have he := hh i (by omega)
        rw [Int.natCast_succ, add_mul, one_mul]
        have hp := ih (by omega)
        omega
    have h₀ := hval 0 (Nat.zero_le _)
    have hlast := hval k le_rfl
    have he := halign k le_rfl
    rcases lt_or_gt_of_ne hΔ with hneg | hpos
    · have hn : Δ + 1 ≤ 0 := by omega
      have h := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hn
      nlinarith
    · have hn : 0 ≤ Δ - 1 := by omega
      have h := mul_nonneg (Int.natCast_nonneg k) hn
      nlinarith
