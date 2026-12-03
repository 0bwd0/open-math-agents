import OMAReductions.R_oeis_a246402_R1

namespace QuadraticPrimeCertificate

private abbrev AlgebraAt (r t : ℕ) := QuadraticAlgebra (ZMod r) (-1) (t : ZMod r)

private def interpret (r t : ℕ) (v : ℕ × ℕ) : AlgebraAt r t :=
  ⟨(v.1 : ZMod r), (v.2 : ZMod r)⟩

private def multiply (N t : ℕ) (v w : ℕ × ℕ) : ℕ × ℕ :=
  ((v.1*w.1+(N-1)*v.2*w.2)%N,
   (v.1*w.2+v.2*w.1+t*v.2*w.2)%N)

private def modularPower (N t : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | fuel+1, n =>
    if n = 0 then (1,0) else
      let z := modularPower N t fuel (n/2)
      let square := multiply N t z z
      if n%2 = 0 then square else multiply N t square (0,1)

private theorem cast_residue {r N : ℕ} (d : r ∣ N) (v : ℕ) :
    ((v%N : ℕ) : ZMod r) = (v : ZMod r) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ d)

private theorem interpret_mul {r N t : ℕ} (d : r ∣ N) (hN : 1 ≤ N) (v w : ℕ × ℕ) :
    interpret r t (multiply N t v w) = interpret r t v * interpret r t w := by
  have hn : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr d
  have hm : ((N-1 : ℕ) : ZMod r) = -1 := by rw [Nat.cast_sub hN, hn]; simp
  ext <;> simp [interpret, multiply, cast_residue d, hm]

private theorem interpret_one (r t : ℕ) : interpret r t (1,0) = 1 := by
  change QuadraticAlgebra.mk ((1 : ℕ) : ZMod r) ((0 : ℕ) : ZMod r) =
    (QuadraticAlgebra.mk 1 0 : AlgebraAt r t)
  simp

private theorem interpret_power {r N t : ℕ} (d : r ∣ N) (hN : 1 ≤ N) (fuel n : ℕ)
    (bound : n < 2^fuel) :
    interpret r t (modularPower N t fuel n) = (interpret r t (0,1)) ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using bound
    subst n
    simpa [modularPower] using interpret_one r t
  | succ fuel ih =>
    by_cases h0 : n = 0
    · subst n
      simpa [modularPower] using interpret_one r t
    have half : n/2 < 2^fuel := by
      rw [pow_succ] at bound
      omega
    simp only [modularPower, if_neg h0]
    split
    · rename_i even
      rw [interpret_mul d hN, ih _ half, ← pow_add]
      congr 1
      omega
    · rename_i odd
      rw [interpret_mul d hN, interpret_mul d hN, ih _ half, ← pow_add, ← pow_succ]
      congr 1
      omega

private def separated (N : ℕ) (v : ℕ × ℕ) : Bool :=
  decide (Nat.Coprime (v.1+N-1) N ∨ Nat.Coprime v.2 N)

private theorem not_one {r N t : ℕ} (hr : r.Prime) (d : r ∣ N) (hN : 1 ≤ N)
    {v : ℕ × ℕ} (sep : separated N v = true) : interpret r t v ≠ 1 := by
  intro h
  have hr1 : (v.1 : ZMod r) = 1 := congrArg (fun z : AlgebraAt r t => z.re) h
  have hr2 : (v.2 : ZMod r) = 0 := congrArg (fun z : AlgebraAt r t => z.im) h
  simp only [separated, decide_eq_true_eq] at sep
  rcases sep with ha | hb
  · have hn := (ZMod.natCast_eq_zero_iff N r).mpr d
    have hz : ((v.1+N-1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hn, hr1]
      simp
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) d ha
  · exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp hr2) d hb

/-- If N were composite, its smallest prime factor r would satisfy r² ≤ N.
The residue algebra modulo r has only r² elements. An element of order N+1
in that algebra is therefore a primality certificate. -/
private theorem criterion (N t fuel : ℕ) (hN : 2 ≤ N) (size : N+1 < 2^fuel)
    (full : modularPower N t fuel (N+1) = (1,0))
    (seps : ∀ q : ℕ, q.Prime → q ∣ N+1 →
      separated N (modularPower N t fuel ((N+1)/q)) = true) : N.Prime := by
  by_contra hcomposite
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have d : r ∣ N := Nat.minFac_dvd N
  let _ : Fact r.Prime := ⟨hr⟩
  let g := interpret r t (0,1)
  have h1 : g ^ (N+1) = 1 := by
    rw [← interpret_power d (by omega) fuel (N+1) size, full, interpret_one]
  have horder : orderOf g = N+1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) h1
    intro q hq hdiv
    have hlt := lt_of_le_of_lt (Nat.div_le_self (N+1) q) size
    change interpret r t (0,1) ^ ((N+1)/q) ≠ 1
    rw [← interpret_power d (by omega) fuel _ hlt]
    exact not_one hr d (by omega) (seps q hq hdiv)
  let eqv := QuadraticAlgebra.equivProd (-1 : ZMod r) (t : ZMod r)
  let _ : Fintype (AlgebraAt r t) := Fintype.ofEquiv _ eqv.symm
  have hcard : Fintype.card (AlgebraAt r t) = r^2 := by
    rw [Fintype.card_congr eqv, Fintype.card_prod, ZMod.card, pow_two]
  have lower : N+1 ≤ r^2 := by
    rw [← hcard, ← horder]
    exact orderOf_le_card_univ
  have upper : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomposite
  omega

private def rowOK (n k t fuel : ℕ) : Bool :=
  let N := 2 * (k*n)^n - 1
  decide (1 ≤ k ∧ 2 ≤ N ∧ N+1 < 2^fuel ∧ modularPower N t fuel (N+1) = (1,0)) &&
    (2*(k*n)).primeFactorsList.eraseDups.all
      (fun q => separated N (modularPower N t fuel ((N+1)/q)))

private theorem row_sound (n k t fuel : ℕ) (hn : 1 ≤ n) (h : rowOK n k t fuel = true) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 * (k * n)^n - 1).Prime := by
  let N := 2 * (k*n)^n - 1
  change (decide (1 ≤ k ∧ 2 ≤ N ∧ N+1 < 2^fuel ∧ modularPower N t fuel (N+1) = (1,0)) &&
    (2*(k*n)).primeFactorsList.eraseDups.all
      (fun q => separated N (modularPower N t fuel ((N+1)/q)))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hN, hsize, hfull⟩, htests⟩ := h
  refine ⟨k, hk, criterion N t fuel hN hsize hfull ?_⟩
  intro q hq hd
  have positive : 0 < 2 * (k*n)^n := by positivity
  have exactN : N+1 = 2 * (k*n)^n := Nat.sub_add_cancel positive
  rw [exactN] at hd
  have small : q ∣ 2*(k*n) := by
    rcases hq.dvd_mul.mp hd with htwo | hpow
    · exact dvd_mul_of_dvd_left htwo _
    · exact dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hpow) _
  apply List.all_eq_true.mp htests q
  rw [List.mem_eraseDups, Nat.mem_primeFactorsList (by positivity)]
  exact ⟨hq, small⟩

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_1 : rowOK 1 2 3 3 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_2 : rowOK 2 1 3 4 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_3 : rowOK 3 1 3 6 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_4 : rowOK 4 2 4 14 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_5 : rowOK 5 2 4 18 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_6 : rowOK 6 6 5 33 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_7 : rowOK 7 3 10 32 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_8 : rowOK 8 6 11 46 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_9 : rowOK 9 3 6 44 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_10 : rowOK 10 2 10 45 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_11 : rowOK 11 5 6 65 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_12 : rowOK 12 18 15 95 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_13 : rowOK 13 22 4 108 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_14 : rowOK 14 11 4 103 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_15 : rowOK 15 5 8 95 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_16 : rowOK 16 15 39 128 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_17 : rowOK 17 30 5 154 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_18 : rowOK 18 2 15 95 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_19 : rowOK 19 34 4 179 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_20 : rowOK 20 4 4 128 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_21 : rowOK 21 52 3 213 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_22 : rowOK 22 9 3 169 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_23 : rowOK 23 27 4 215 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_24 : rowOK 24 6 5 174 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_25 : rowOK 25 30 12 240 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_26 : rowOK 26 21 29 238 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_27 : rowOK 27 14 3 233 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_28 : rowOK 28 4 4 192 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_29 : rowOK 29 14 4 253 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_30 : rowOK 30 18 17 274 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_31 : rowOK 31 18 5 284 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_32 : rowOK 32 68 4 356 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_33 : rowOK 33 60 5 363 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_34 : rowOK 34 107 3 404 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_35 : rowOK 35 81 6 403 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_36 : rowOK 36 95 12 424 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_37 : rowOK 37 193 9 475 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_38 : rowOK 38 16 3 353 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_39 : rowOK 39 111 10 473 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_40 : rowOK 40 98 4 479 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_41 : rowOK 41 2 3 262 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_42 : rowOK 42 22 15 415 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_43 : rowOK 43 97 6 519 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_44 : rowOK 44 23 4 441 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_45 : rowOK 45 9 10 391 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_46 : rowOK 46 47 3 511 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_47 : rowOK 47 24 5 478 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_48 : rowOK 48 38 12 521 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_49 : rowOK 49 166 3 638 = true := by decide +kernel

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1500000 in
private theorem row_50 : rowOK 50 81 9 601 = true := by decide +kernel

theorem finite_range : OMA.R_oeis_a246402_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · exact row_sound 1 2 3 3 (by decide) row_1
  · exact row_sound 2 1 3 4 (by decide) row_2
  · exact row_sound 3 1 3 6 (by decide) row_3
  · exact row_sound 4 2 4 14 (by decide) row_4
  · exact row_sound 5 2 4 18 (by decide) row_5
  · exact row_sound 6 6 5 33 (by decide) row_6
  · exact row_sound 7 3 10 32 (by decide) row_7
  · exact row_sound 8 6 11 46 (by decide) row_8
  · exact row_sound 9 3 6 44 (by decide) row_9
  · exact row_sound 10 2 10 45 (by decide) row_10
  · exact row_sound 11 5 6 65 (by decide) row_11
  · exact row_sound 12 18 15 95 (by decide) row_12
  · exact row_sound 13 22 4 108 (by decide) row_13
  · exact row_sound 14 11 4 103 (by decide) row_14
  · exact row_sound 15 5 8 95 (by decide) row_15
  · exact row_sound 16 15 39 128 (by decide) row_16
  · exact row_sound 17 30 5 154 (by decide) row_17
  · exact row_sound 18 2 15 95 (by decide) row_18
  · exact row_sound 19 34 4 179 (by decide) row_19
  · exact row_sound 20 4 4 128 (by decide) row_20
  · exact row_sound 21 52 3 213 (by decide) row_21
  · exact row_sound 22 9 3 169 (by decide) row_22
  · exact row_sound 23 27 4 215 (by decide) row_23
  · exact row_sound 24 6 5 174 (by decide) row_24
  · exact row_sound 25 30 12 240 (by decide) row_25
  · exact row_sound 26 21 29 238 (by decide) row_26
  · exact row_sound 27 14 3 233 (by decide) row_27
  · exact row_sound 28 4 4 192 (by decide) row_28
  · exact row_sound 29 14 4 253 (by decide) row_29
  · exact row_sound 30 18 17 274 (by decide) row_30
  · exact row_sound 31 18 5 284 (by decide) row_31
  · exact row_sound 32 68 4 356 (by decide) row_32
  · exact row_sound 33 60 5 363 (by decide) row_33
  · exact row_sound 34 107 3 404 (by decide) row_34
  · exact row_sound 35 81 6 403 (by decide) row_35
  · exact row_sound 36 95 12 424 (by decide) row_36
  · exact row_sound 37 193 9 475 (by decide) row_37
  · exact row_sound 38 16 3 353 (by decide) row_38
  · exact row_sound 39 111 10 473 (by decide) row_39
  · exact row_sound 40 98 4 479 (by decide) row_40
  · exact row_sound 41 2 3 262 (by decide) row_41
  · exact row_sound 42 22 15 415 (by decide) row_42
  · exact row_sound 43 97 6 519 (by decide) row_43
  · exact row_sound 44 23 4 441 (by decide) row_44
  · exact row_sound 45 9 10 391 (by decide) row_45
  · exact row_sound 46 47 3 511 (by decide) row_46
  · exact row_sound 47 24 5 478 (by decide) row_47
  · exact row_sound 48 38 12 521 (by decide) row_48
  · exact row_sound 49 166 3 638 (by decide) row_49
  · exact row_sound 50 81 9 601 (by decide) row_50

end QuadraticPrimeCertificate

theorem OMA.solution : OMA.R_oeis_a246402_R1.H1 := QuadraticPrimeCertificate.finite_range
