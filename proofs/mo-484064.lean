import OMAStatements.S_mo_484064

private lemma prime_dvd_mersenne_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ p - 1) : p < q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hpow_ge : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hmod : (2 : ZMod q) ^ p = 1 := by
    have hq0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hq0
    exact sub_eq_zero.mp hq0
  have h2ne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h1 : (1 : ZMod q) = 0 := by
      have hsub := congrArg (fun x : ZMod q => x - 1) h
      have h21 : (2 : ZMod q) - 1 = 1 := by ring
      rw [h21, sub_self] at hsub
      exact hsub
    exact one_ne_zero h1
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hmod
    exact zero_ne_one hmod
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne0
  have hupow : u ^ p = 1 := by
    ext
    simpa [u] using hmod
  have hune1 : u ≠ 1 := by
    intro h
    apply h2ne1
    exact congrArg Units.val h
  have hord_dvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hupow
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h
    exact hune1 (orderOf_eq_one_iff.mp h)
  have hord_eq : orderOf u = p := (Nat.dvd_prime hp).mp hord_dvd |>.resolve_left hord_ne1
  have hdvd_card : p ∣ Fintype.card (ZMod q)ˣ := hord_eq ▸ orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hle : p ≤ q - 1 := Nat.le_of_dvd hq1_pos hdvd_card
  omega

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hp.one_le)
    omega
  have hne : 2 ^ p - 1 ≠ 0 := hpos.ne'
  rw [ArithmeticFunction.cardFactors_apply]
  set L := (2 ^ p - 1).primeFactorsList
  have hprod_ge : p ^ L.length ≤ L.prod := by
    have hbound : ∀ l : List ℕ, (∀ q ∈ l, p ≤ q) → p ^ l.length ≤ l.prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons q qs ih =>
          simp only [List.length_cons, List.prod_cons, pow_succ']
          have hq := hl q (by simp)
          have hqs := ih (fun r hr => hl r (by simp [hr]))
          exact Nat.mul_le_mul hq hqs
    apply hbound L
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactorsList hq
    exact (prime_dvd_mersenne_gt hp hqp hqd).le
  have hprod_eq : L.prod = 2 ^ p - 1 := Nat.prod_primeFactorsList hne
  have hle_2p : p ^ L.length ≤ 2 ^ p := by
    calc p ^ L.length ≤ L.prod := hprod_ge
      _ = 2 ^ p - 1 := hprod_eq
      _ ≤ 2 ^ p := Nat.sub_le _ _
  have hle_real : ((p : ℝ) ^ L.length) ≤ (2 : ℝ) ^ p := by exact_mod_cast hle_2p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog_le : Real.log ((p : ℝ) ^ L.length) ≤ Real.log ((2 : ℝ) ^ p) :=
    Real.log_le_log (pow_pos hp_pos _) hle_real
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hmul : (L.length : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) := by
    calc (L.length : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * Real.log 2 := hlog_le
      _ ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 hp_pos.le
      _ = (p : ℝ) := mul_one _
  exact (le_div_iff₀ hlogp_pos).mpr hmul
