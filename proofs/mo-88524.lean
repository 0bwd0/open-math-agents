import OMAStatements.S_mo_88524

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_88524.main := by
  intro p d hp hd
  have hp_pos : (0 : ℤ) < p := by positivity
  have hp_gt1 : (1 : ℤ) < p := by exact_mod_cast hp
  constructor
  · have hsum : (∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i) =
        ∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← map_pow]
    rw [hsum]
    have hgeom : (1 - C (p : ℤ) * X) * (∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i) =
        1 - (C (p : ℤ) * X) ^ d := by
      have h := geom_sum_mul (C (p : ℤ) * X) d
      have h' : (∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i) * (1 - C (p : ℤ) * X) =
          1 - (C (p : ℤ) * X) ^ d := by
        linear_combination -h
      rwa [mul_comm] at h'
    rw [hgeom, mul_pow, ← map_pow]
    have hpow : X * (X : ℤ[X]) ^ (d - 1) = X ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [mul_assoc, hpow]
    ring
  · intro U V hUV
    have hcoeff0 : U.coeff 0 = 1 := by
      have h := congrArg (fun q : ℤ[X] => q.coeff 0) hUV
      simp [sub_mul, mul_assoc] at h
      exact h
    have hcoeff_succ : ∀ k : ℕ,
        U.coeff (k + 1) - (p : ℤ) * U.coeff k + (p : ℤ) ^ d * V.coeff k = 0 := by
      intro k
      have h := congrArg (fun q : ℤ[X] => q.coeff (k + 1)) hUV
      simp only [coeff_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_mul, one_mul,
        coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul] at h
      exact h
    have hdvd : ∀ k : ℕ, (p : ℤ) ^ d ∣ U.coeff k - (p : ℤ) ^ k := by
      intro k
      induction k with
      | zero =>
        simp [hcoeff0]
      | succ k ih =>
        have hstep : U.coeff (k + 1) - (p : ℤ) ^ (k + 1) =
            (p : ℤ) * (U.coeff k - (p : ℤ) ^ k) - (p : ℤ) ^ d * V.coeff k := by
          have hk := hcoeff_succ k
          rw [pow_succ']
          linarith
        rw [hstep]
        exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)
    have hU_ne : U.coeff (d - 1) ≠ 0 := by
      intro hzero
      have h1 : (p : ℤ) ^ d ∣ (p : ℤ) ^ (d - 1) := by
        have h := hdvd (d - 1)
        rw [hzero, zero_sub, dvd_neg] at h
        exact h
      have hpos : (0 : ℤ) < (p : ℤ) ^ (d - 1) := pow_pos hp_pos _
      have hle : (p : ℤ) ^ d ≤ (p : ℤ) ^ (d - 1) := Int.le_of_dvd hpos h1
      have hlt : (p : ℤ) ^ (d - 1) < (p : ℤ) ^ d := by
        have hpow_eq : (p : ℤ) ^ d = (p : ℤ) ^ (d - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow_eq]
        nlinarith
      omega
    have hU_deg : d - 1 ≤ U.natDegree := Polynomial.le_natDegree_of_ne_zero hU_ne
    have hU_ne0 : U ≠ 0 := by
      intro h0
      simp [h0] at hU_ne
    have hV_ne : V.coeff U.natDegree ≠ 0 := by
      intro hzero
      have hk := hcoeff_succ U.natDegree
      have htop : U.coeff (U.natDegree + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
      rw [htop, hzero] at hk
      have hlead : U.coeff U.natDegree = 0 := by
        have hp_ne : (p : ℤ) ≠ 0 := hp_pos.ne'
        have : (p : ℤ) * U.coeff U.natDegree = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hp_ne
      exact (Polynomial.leadingCoeff_ne_zero.mpr hU_ne0) hlead
    have hV_deg : d - 1 ≤ V.natDegree :=
      hU_deg.trans (Polynomial.le_natDegree_of_ne_zero hV_ne)
    exact ⟨hU_deg, hV_deg⟩
