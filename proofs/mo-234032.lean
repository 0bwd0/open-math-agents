import OMAStatements.S_mo_234032

namespace OMA.P_mo_234032

open OMA.S_mo_234032 Finset Filter

private lemma sum_bernoulli_mul_prod {M : ℕ} (p : ℝ) (u : Fin M → ℝ) :
    ∑ S : Finset (Fin M), p ^ S.card * (1 - p) ^ (M - S.card) * ∏ j ∈ S, u j =
      ∏ j : Fin M, (1 - p + p * u j) := by
  have h := Finset.prod_add (fun j : Fin M => p * u j) (fun _ : Fin M => 1 - p) (Finset.univ : Finset (Fin M))
  rw [Finset.powerset_univ] at h
  have h1 : ∏ j : Fin M, (1 - p + p * u j) = ∏ j : Fin M, (p * u j + (1 - p)) := by
    congr 1; ext j; ring
  rw [h1, h]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hcard : (Finset.univ \ S).card = M - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  ring

private lemma bernoulli_nonneg {M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin M)) :
    0 ≤ p ^ S.card * (1 - p) ^ (M - S.card) := by
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma two_pow_mul_exp_neg_two_lt_half {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ))) < 1 / 2 := by
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrew : (2 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ))) = (2 * Real.exp (-2)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hrew]
  have hexp2 : Real.exp (-2 : ℝ) = ((Real.exp 1) ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]
    norm_num
  have hbase : 2 * Real.exp (-2 : ℝ) < 1 / 2 := by
    rw [hexp2, mul_inv_lt_iff₀ (by positivity)]
    nlinarith
  have hle1 : (2 * Real.exp (-2 : ℝ)) ^ n ≤ (2 * Real.exp (-2 : ℝ)) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hn
  rw [pow_one] at hle1
  exact lt_of_le_of_lt hle1 hbase

private lemma bernoulli_badSize_lt_half {n M : ℕ} (hn : 1 ≤ n) (_hM : 0 < M)
    {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hpM : p * (M : ℝ) = 2 * (n : ℝ) / ε ^ 2) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) => ⌊(4 * (n : ℝ)) / ε ^ 2⌋₊ < S.card),
        p ^ S.card * (1 - p) ^ (M - S.card) < 1 / 2 := by
  let w : Finset (Fin M) → ℝ := fun S => p ^ S.card * (1 - p) ^ (M - S.card)
  have hw_nonneg : ∀ S, 0 ≤ w S := fun S => bernoulli_nonneg hp0.le hp1 S
  have hε2pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  let badSize : Finset (Finset (Fin M)) :=
    Finset.univ.filter (fun S => ⌊(4 * (n : ℝ)) / ε ^ 2⌋₊ < S.card)
  have hstep1 : ∑ S ∈ badSize, w S ≤
      Real.exp (-(4 * (n : ℝ) / ε ^ 2)) *
        ∑ S : Finset (Fin M), w S * ∏ _j ∈ S, Real.exp 1 := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ badSize, w S
        ≤ ∑ S ∈ badSize, Real.exp (-(4 * (n : ℝ) / ε ^ 2)) * (w S * ∏ _j ∈ S, Real.exp 1) := by
          apply Finset.sum_le_sum
          intro S hS
          have hSlt : ⌊4 * (n : ℝ) / ε ^ 2⌋₊ < S.card := (Finset.mem_filter.mp hS).2
          have hSreal : 4 * (n : ℝ) / ε ^ 2 < (S.card : ℝ) := by
            have hfl : 4 * (n : ℝ) / ε ^ 2 < (⌊4 * (n : ℝ) / ε ^ 2⌋₊ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have hle : ((⌊4 * (n : ℝ) / ε ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast hSlt
            push_cast at hle
            linarith
          rw [Finset.prod_const, ← Real.exp_nat_mul, mul_one]
          have hexp1 : 1 ≤ Real.exp (-(4 * (n : ℝ) / ε ^ 2)) * Real.exp (S.card : ℝ) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          have hwS : 0 ≤ w S := hw_nonneg S
          nlinarith
      _ ≤ ∑ S : Finset (Fin M), Real.exp (-(4 * (n : ℝ) / ε ^ 2)) * (w S * ∏ _j ∈ S, Real.exp 1) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro S
          exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (hw_nonneg S) (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)))
  have hprod_eval : ∑ S : Finset (Fin M), w S * ∏ _j ∈ S, Real.exp 1 =
      (1 + p * (Real.exp 1 - 1)) ^ M := by
    rw [sum_bernoulli_mul_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; ring
  have hprod_le : (1 + p * (Real.exp 1 - 1)) ^ M ≤ Real.exp (p * (M : ℝ) * (Real.exp 1 - 1)) := by
    have hbase : 1 + p * (Real.exp 1 - 1) ≤ Real.exp (p * (Real.exp 1 - 1)) := by
      have := Real.add_one_le_exp (p * (Real.exp 1 - 1))
      linarith
    have hpos : 0 ≤ 1 + p * (Real.exp 1 - 1) := by
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    calc (1 + p * (Real.exp 1 - 1)) ^ M
        ≤ (Real.exp (p * (Real.exp 1 - 1))) ^ M := pow_le_pow_left₀ hpos hbase M
      _ = Real.exp ((M : ℝ) * (p * (Real.exp 1 - 1))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (p * (M : ℝ) * (Real.exp 1 - 1)) := by ring_nf
  have hfinal : Real.exp (-(4 * (n : ℝ) / ε ^ 2)) * Real.exp (p * (M : ℝ) * (Real.exp 1 - 1)) < 1 / 2 := by
    rw [← Real.exp_add, hpM]
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpm_ge : 8 ≤ 2 * (n : ℝ) / ε ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hε2le : ε ^ 2 ≤ 1 / 4 := by nlinarith
      rw [le_div_iff₀ hε2pos]
      nlinarith
    have hexp_lt : -(4 * (n : ℝ) / ε ^ 2) + 2 * (n : ℝ) / ε ^ 2 * (Real.exp 1 - 1) < -1 := by
      have : -(4 * (n : ℝ) / ε ^ 2) + 2 * (n : ℝ) / ε ^ 2 * (Real.exp 1 - 1) =
          (2 * (n : ℝ) / ε ^ 2) * (Real.exp 1 - 3) := by ring
      rw [this]
      nlinarith
    calc Real.exp (-(4 * (n : ℝ) / ε ^ 2) + 2 * (n : ℝ) / ε ^ 2 * (Real.exp 1 - 1))
        < Real.exp (-1) := Real.exp_lt_exp.mpr hexp_lt
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ < 1 / 2 := by
          rw [inv_eq_one_div]
          exact one_div_lt_one_div_of_lt (by norm_num) he_gt
  calc ∑ S ∈ badSize, w S
      ≤ Real.exp (-(4 * (n : ℝ) / ε ^ 2)) * (1 + p * (Real.exp 1 - 1)) ^ M := by
        rw [← hprod_eval]; exact hstep1
    _ ≤ Real.exp (-(4 * (n : ℝ) / ε ^ 2)) * Real.exp (p * (M : ℝ) * (Real.exp 1 - 1)) := by
        exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ < 1 / 2 := hfinal

private lemma bernoulli_badRow_lt_exp {n M : ℕ}
    {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hpM : p * (M : ℝ) = 2 * (n : ℝ) / ε ^ 2)
    (row : Fin M → Bool)
    (hrow : (1 / 2 + ε) * (M : ℝ) < ((Finset.univ.filter (fun j => row j = true)).card : ℝ)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin M) =>
        ¬ (S.card < 2 * (S.filter (fun j => row j = true)).card)),
        p ^ S.card * (1 - p) ^ (M - S.card) < Real.exp (-(2 * (n : ℝ))) := by
  let w : Finset (Fin M) → ℝ := fun S => p ^ S.card * (1 - p) ^ (M - S.card)
  have hw_nonneg : ∀ S, 0 ≤ w S := fun S => bernoulli_nonneg hp0.le hp1 S
  let badR : Finset (Finset (Fin M)) :=
    Finset.univ.filter (fun S => ¬ (S.card < 2 * (S.filter (fun j => row j = true)).card))
  let u : Fin M → ℝ := fun j => if row j = true then (1 + ε)⁻¹ else (1 + ε)
  have hu_pos : ∀ j, 0 < u j := by intro j; dsimp [u]; split_ifs <;> positivity
  have hstep1 : ∑ S ∈ badR, w S ≤ ∑ S : Finset (Fin M), w S * ∏ j ∈ S, u j := by
    calc ∑ S ∈ badR, w S
        ≤ ∑ S ∈ badR, w S * ∏ j ∈ S, u j := by
          apply Finset.sum_le_sum
          intro S hS
          have hfail : ¬ (S.card < 2 * (S.filter (fun j => row j = true)).card) :=
            (Finset.mem_filter.mp hS).2
          set O := S.filter (fun j => row j = true)
          set Z := S.filter (fun j => row j ≠ true)
          have hOZ_card : O.card + Z.card = S.card := by
            simp only [O, Z, Finset.card_filter, ← Finset.sum_add_distrib]
            calc ∑ j ∈ S, ((if row j = true then 1 else 0) + (if row j ≠ true then 1 else 0))
                = ∑ _j ∈ S, 1 := Finset.sum_congr rfl (fun j _ => by by_cases h : row j = true <;> simp [h])
              _ = S.card := by simp
          have hOZ : O.card ≤ Z.card := by omega
          have hprod_ge : 1 ≤ ∏ j ∈ S, u j := by
            have hsplit : ∏ j ∈ S, u j = (∏ j ∈ O, u j) * (∏ j ∈ Z, u j) :=
              (Finset.prod_filter_mul_prod_filter_not S (fun j => row j = true) u).symm
            have hO_prod : ∏ j ∈ O, u j = ((1 + ε)⁻¹) ^ O.card := by
              calc ∏ j ∈ O, u j = ∏ _j ∈ O, (1 + ε)⁻¹ := by
                    apply Finset.prod_congr rfl
                    intro j hj
                    simp [u, (Finset.mem_filter.mp hj).2]
                _ = ((1 + ε)⁻¹) ^ O.card := Finset.prod_const _
            have hZ_prod : ∏ j ∈ Z, u j = (1 + ε) ^ Z.card := by
              calc ∏ j ∈ Z, u j = ∏ _j ∈ Z, (1 + ε) := by
                    apply Finset.prod_congr rfl
                    intro j hj
                    simp [u, (Finset.mem_filter.mp hj).2]
                _ = (1 + ε) ^ Z.card := Finset.prod_const _
            rw [hsplit, hO_prod, hZ_prod, inv_pow]
            have h1ε : 1 ≤ 1 + ε := by linarith
            have hpow_le : (1 + ε) ^ O.card ≤ (1 + ε) ^ Z.card := pow_le_pow_right₀ h1ε hOZ
            have hpow_pos : 0 < (1 + ε) ^ O.card := by positivity
            rw [inv_mul_eq_div, one_le_div hpow_pos]
            exact hpow_le
          have hwS := hw_nonneg S
          nlinarith
      _ ≤ ∑ S : Finset (Fin M), w S * ∏ j ∈ S, u j := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro S
          exact mul_nonneg (hw_nonneg S) (Finset.prod_nonneg (fun j _ => (hu_pos j).le))
  rw [sum_bernoulli_mul_prod] at hstep1
  set Oall := Finset.univ.filter (fun j : Fin M => row j = true)
  set Zall := Finset.univ.filter (fun j : Fin M => row j ≠ true)
  have hcard_sum : Oall.card + Zall.card = M := by
    simp only [Oall, Zall, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ j : Fin M, ((if row j = true then 1 else 0) + (if row j ≠ true then 1 else 0))
        = ∑ _j : Fin M, 1 := Finset.sum_congr rfl (fun j _ => by by_cases h : row j = true <;> simp [h])
      _ = M := by simp
  have hprod_split : ∏ j : Fin M, (1 - p + p * u j) =
      (1 - p + p * (1 + ε)⁻¹) ^ Oall.card * (1 - p + p * (1 + ε)) ^ Zall.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => row j = true)]
    congr 1
    · calc ∏ j ∈ Oall, (1 - p + p * u j)
          = ∏ _j ∈ Oall, (1 - p + p * (1 + ε)⁻¹) := by
            apply Finset.prod_congr rfl
            intro j hj
            simp [u, (Finset.mem_filter.mp hj).2]
        _ = _ := Finset.prod_const _
    · calc ∏ j ∈ Zall, (1 - p + p * u j)
          = ∏ _j ∈ Zall, (1 - p + p * (1 + ε)) := by
            apply Finset.prod_congr rfl
            intro j hj
            simp [u, (Finset.mem_filter.mp hj).2]
        _ = _ := Finset.prod_const _
  have hO_term : (1 - p + p * (1 + ε)⁻¹) ^ Oall.card ≤
      Real.exp ((Oall.card : ℝ) * (-(p * ε / (1 + ε)))) := by
    have h1 : 1 - p + p * (1 + ε)⁻¹ = -(p * ε / (1 + ε)) + 1 := by field_simp; ring
    have hpos : 0 ≤ 1 - p + p * (1 + ε)⁻¹ :=
      add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp0.le (by positivity))
    calc (1 - p + p * (1 + ε)⁻¹) ^ Oall.card
        ≤ (Real.exp (-(p * ε / (1 + ε)))) ^ Oall.card := by
          apply pow_le_pow_left₀ hpos; rw [h1]; exact Real.add_one_le_exp _
      _ = Real.exp ((Oall.card : ℝ) * (-(p * ε / (1 + ε)))) := by rw [← Real.exp_nat_mul]
  have hZ_term : (1 - p + p * (1 + ε)) ^ Zall.card ≤
      Real.exp ((Zall.card : ℝ) * (p * ε)) := by
    have h1 : 1 - p + p * (1 + ε) = p * ε + 1 := by ring
    have hpos : 0 ≤ 1 - p + p * (1 + ε) :=
      add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp0.le (by linarith))
    calc (1 - p + p * (1 + ε)) ^ Zall.card
        ≤ (Real.exp (p * ε)) ^ Zall.card := by
          apply pow_le_pow_left₀ hpos; rw [h1]; exact Real.add_one_le_exp _
      _ = Real.exp ((Zall.card : ℝ) * (p * ε)) := by rw [← Real.exp_nat_mul]
  have hexp_lt : (Oall.card : ℝ) * (-(p * ε / (1 + ε))) + (Zall.card : ℝ) * (p * ε) < -(2 * (n : ℝ)) := by
    have hZb : (Zall.card : ℝ) = (M : ℝ) - (Oall.card : ℝ) := by
      have : (Oall.card : ℝ) + (Zall.card : ℝ) = (M : ℝ) := by exact_mod_cast hcard_sum
      linarith
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hnum : (Oall.card : ℝ) * (-(p * ε / (1 + ε))) + (Zall.card : ℝ) * (p * ε) =
        (p * ε / (1 + ε)) * ((M : ℝ) * (1 + ε) - (Oall.card : ℝ) * (2 + ε)) := by
      rw [hZb]; field_simp; ring
    rw [hnum]
    have hinner : (M : ℝ) * (1 + ε) - (Oall.card : ℝ) * (2 + ε) < -(M : ℝ) * (3 / 2 * ε) := by
      nlinarith
    have hfac_pos : 0 < p * ε / (1 + ε) := by positivity
    have hmul : (p * ε / (1 + ε)) * ((M : ℝ) * (1 + ε) - (Oall.card : ℝ) * (2 + ε)) <
        (p * ε / (1 + ε)) * (-(M : ℝ) * (3 / 2 * ε)) :=
      mul_lt_mul_of_pos_left hinner hfac_pos
    have hrhs : (p * ε / (1 + ε)) * (-(M : ℝ) * (3 / 2 * ε)) ≤ -(2 * (n : ℝ)) := by
      have hrew : (p * ε / (1 + ε)) * (-(M : ℝ) * (3 / 2 * ε)) =
          -(p * (M : ℝ) * ε ^ 2) * ((3 / 2) / (1 + ε)) := by ring
      rw [hrew, hpM]
      have hsimp : 2 * (n : ℝ) / ε ^ 2 * ε ^ 2 = 2 * (n : ℝ) := by field_simp
      rw [hsimp]
      have hfrac : 1 ≤ (3 / 2 : ℝ) / (1 + ε) := by rw [one_le_div h1ε_pos]; linarith
      nlinarith
    linarith
  have hZnn : 0 ≤ 1 - p + p * (1 + ε) :=
    add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp0.le (by linarith))
  calc ∑ S ∈ badR, w S
      ≤ (1 - p + p * (1 + ε)⁻¹) ^ Oall.card * (1 - p + p * (1 + ε)) ^ Zall.card := by
        rw [← hprod_split]; exact hstep1
    _ ≤ Real.exp ((Oall.card : ℝ) * (-(p * ε / (1 + ε)))) * Real.exp ((Zall.card : ℝ) * (p * ε)) := by
        exact mul_le_mul hO_term hZ_term (pow_nonneg hZnn _) (Real.exp_pos _).le
    _ = Real.exp ((Oall.card : ℝ) * (-(p * ε / (1 + ε))) + (Zall.card : ℝ) * (p * ε)) := by
        rw [← Real.exp_add]
    _ < Real.exp (-(2 * (n : ℝ))) := Real.exp_lt_exp.mpr hexp_lt

private lemma exists_good_subset {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (A : Fin (2 ^ n) → Fin M → Bool)
    (hA : ∀ i, (1 / 2 + ε) * (M : ℝ) < ((Finset.univ.filter (fun j => A i j = true)).card : ℝ)) :
    ∃ S : Finset (Fin M), S.card ≤ ⌊(4 * (n : ℝ)) / ε ^ 2⌋₊ ∧
      ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card := by
  by_cases hMle : (M : ℝ) ≤ 4 * (n : ℝ) / ε ^ 2
  · refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_floor hMle
    · intro i
      rw [Finset.card_univ, Fintype.card_fin]
      have hi := hA i
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hgt : (M : ℝ) < 2 * ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) := by
        nlinarith
      exact_mod_cast hgt
  · push Not at hMle
    set p : ℝ := (2 * (n : ℝ) / ε ^ 2) / (M : ℝ) with hp_def
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hε2pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hpM : p * (M : ℝ) = 2 * (n : ℝ) / ε ^ 2 := by
      rw [hp_def]; field_simp
    have hp0 : 0 < p := by
      rw [hp_def]; positivity
    have hp_lt_half : p < 1 / 2 := by
      rw [hp_def, div_lt_iff₀ hMpos]
      have hhalf : 2 * (n : ℝ) / ε ^ 2 = (1 / 2) * (4 * (n : ℝ) / ε ^ 2) := by ring
      linarith
    have hp1 : p ≤ 1 := by linarith
    let w : Finset (Fin M) → ℝ := fun S => p ^ S.card * (1 - p) ^ (M - S.card)
    have hw_nonneg : ∀ S, 0 ≤ w S := fun S => bernoulli_nonneg hp0.le hp1 S
    have hsum_w : ∑ S : Finset (Fin M), w S = 1 := by
      have h := sum_bernoulli_mul_prod p (fun _ : Fin M => (1 : ℝ))
      simp only [Finset.prod_const_one, mul_one, sub_add_cancel] at h
      exact h
    let badSize : Finset (Finset (Fin M)) :=
      Finset.univ.filter (fun S => ⌊(4 * (n : ℝ)) / ε ^ 2⌋₊ < S.card)
    let badRow (i : Fin (2 ^ n)) : Finset (Finset (Fin M)) :=
      Finset.univ.filter (fun S => ¬ (S.card < 2 * (S.filter (fun j => A i j = true)).card))
    have hbadSize : ∑ S ∈ badSize, w S < 1 / 2 :=
      bernoulli_badSize_lt_half hn hM hε0 hε1 hp0 hp1 hpM
    have hsum_badRows : ∑ i : Fin (2 ^ n), ∑ S ∈ badRow i, w S < 1 / 2 := by
      have hle : ∑ i : Fin (2 ^ n), ∑ S ∈ badRow i, w S <
          ∑ _i : Fin (2 ^ n), Real.exp (-(2 * (n : ℝ))) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
        intro i _
        exact bernoulli_badRow_lt_exp hε0 hε1 hp0 hp1 hpM (A i) (hA i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hle
      exact lt_trans hle (two_pow_mul_exp_neg_two_lt_half hn)
    by_contra hnone
    push Not at hnone
    have hcov : ∀ S : Finset (Fin M),
        w S ≤ (if S ∈ badSize then w S else 0) + ∑ i : Fin (2 ^ n), (if S ∈ badRow i then w S else 0) := by
      intro S
      by_cases hS : S ∈ badSize
      · simp only [hS, ↓reduceIte]
        have hsum_nn : 0 ≤ ∑ i : Fin (2 ^ n), (if S ∈ badRow i then w S else 0) :=
          Finset.sum_nonneg (fun i _ => by split_ifs; exact hw_nonneg S; exact le_rfl)
        linarith
      · have hSle : S.card ≤ ⌊4 * (n : ℝ) / ε ^ 2⌋₊ := by
          simp only [badSize, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hS
          exact hS
        obtain ⟨i₀, hi₀⟩ := hnone S hSle
        have hi₀_mem : S ∈ badRow i₀ := by
          simp only [badRow, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          exact hi₀
        have hterm : w S ≤ ∑ i : Fin (2 ^ n), (if S ∈ badRow i then w S else 0) := by
          have := Finset.single_le_sum (f := fun i => if S ∈ badRow i then w S else 0)
            (fun i _ => by split_ifs; exact hw_nonneg S; exact le_rfl) (Finset.mem_univ i₀)
          simpa [hi₀_mem] using this
        simp only [hS, ↓reduceIte, zero_add]
        exact hterm
    have hsum_le : ∑ S : Finset (Fin M), w S ≤
        (∑ S ∈ badSize, w S) + ∑ i : Fin (2 ^ n), ∑ S ∈ badRow i, w S := by
      calc ∑ S : Finset (Fin M), w S
          ≤ ∑ S : Finset (Fin M), ((if S ∈ badSize then w S else 0) +
              ∑ i : Fin (2 ^ n), (if S ∈ badRow i then w S else 0)) :=
            Finset.sum_le_sum (fun S _ => hcov S)
        _ = (∑ S : Finset (Fin M), if S ∈ badSize then w S else 0) +
              ∑ S : Finset (Fin M), ∑ i : Fin (2 ^ n), (if S ∈ badRow i then w S else 0) :=
            Finset.sum_add_distrib
        _ = (∑ S ∈ badSize, w S) + ∑ i : Fin (2 ^ n), ∑ S ∈ badRow i, w S := by
            congr 1
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    linarith

private lemma worst_le_of_eps (n : ℕ) (hn : 1 ≤ n) (α ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    worst n α (1 / 2 + ε) ≤ ⌊(4 * (n : ℝ)) / ε ^ 2⌋₊ := by
  unfold worst
  apply Nat.sInf_le
  intro A hA
  exact exists_good_subset hn (Nat.pow_pos (by norm_num)) hε0 hε1 A hA

-- Lower bound via circulant matrix
private lemma circulant_lower_bound {n L : ℕ} (hn : 3 ≤ n) (hL : 0 < L)
    {β : ℝ} (hβ : β < 1 / 2 + 2 / ((2 ^ n : ℕ) : ℝ)) :
    ∀ k : ℕ, (∀ A : Fin (2 ^ n) → Fin (2 ^ n * L) → Bool,
      (∀ i, β * ((2 ^ n * L : ℕ) : ℝ) < ((Finset.univ.filter (fun j => A i j = true)).card : ℝ)) →
      ∃ S : Finset (Fin (2 ^ n * L)), S.card ≤ k ∧
        ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card) →
      2 ^ n ≤ 4 * k := by
  intro k hk
  set N := 2 ^ n with hN_def
  have hN8 : 8 ≤ N := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa [hN_def] using this
  have hNpos : 0 < N := by omega
  have hNeven : 2 * (N / 2) = N := by
    have h2dvd : 2 ∣ N := by
      rw [hN_def]
      exact dvd_pow_self 2 (by omega)
    omega
  have hhalf_lt : N / 2 + 2 ≤ N := by omega
  let A : Fin N → Fin (N * L) → Bool := fun i j => decide ((j.val % N + N - i.val) % N < N / 2 + 2)
  -- Helper: involution on Fin N
  have hcard_inv : ∀ r : ℕ, r < N →
      (Finset.univ.filter (fun t : Fin N => (r + N - t.val) % N < N / 2 + 2)).card = N / 2 + 2 := by
    intro r hr
    let f : Fin N ≃ Fin N :=
      { toFun := fun t => ⟨(r + N - t.val) % N, Nat.mod_lt _ hNpos⟩
        invFun := fun t => ⟨(r + N - t.val) % N, Nat.mod_lt _ hNpos⟩
        left_inv := fun t => by
          ext; dsimp
          have ht := t.isLt
          by_cases h1 : t.val ≤ r
          · have h2 : (r + N - t.val) % N = r - t.val := by
              have : r + N - t.val = (r - t.val) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have : r + N - (r - t.val) = t.val + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · have h2 : (r + N - t.val) % N = r + N - t.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h2]
            have : r + N - (r + N - t.val) = t.val := by omega
            rw [this, Nat.mod_eq_of_lt ht]
        right_inv := fun t => by
          ext; dsimp
          have ht := t.isLt
          by_cases h1 : t.val ≤ r
          · have h2 : (r + N - t.val) % N = r - t.val := by
              have : r + N - t.val = (r - t.val) + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have : r + N - (r - t.val) = t.val + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          · have h2 : (r + N - t.val) % N = r + N - t.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h2]
            have : r + N - (r + N - t.val) = t.val := by omega
            rw [this, Nat.mod_eq_of_lt ht] }
    have hbij : (Finset.univ.filter (fun t : Fin N => (r + N - t.val) % N < N / 2 + 2)).card =
        (Finset.univ.filter (fun t : Fin N => t.val < N / 2 + 2)).card := by
      apply Finset.card_bij (fun t _ => f t)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht
      · intro a _ b _ hab
        exact f.injective hab
      · intro b hb
        refine ⟨f.symm b, ?_, f.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hfb : (f (f.symm b)).val = b.val := congrArg Fin.val (f.apply_symm_apply b)
        dsimp [f] at hfb ⊢
        rwa [hfb]
    rw [hbij]
    have hsub : (Finset.univ.filter (fun t : Fin N => t.val < N / 2 + 2)).card = N / 2 + 2 := by
      have himg : Finset.univ.filter (fun t : Fin N => t.val < N / 2 + 2) =
          (Finset.range (N / 2 + 2)).attach.image (fun x => ⟨x.val, by have := Finset.mem_range.mp x.prop; omega⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro ht; exact ⟨t.val, ht, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [himg, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    exact hsub
  have hcol : ∀ j : Fin (N * L),
      (Finset.univ.filter (fun i : Fin N => A i j = true)).card = N / 2 + 2 := by
    intro j
    have : Finset.univ.filter (fun i : Fin N => A i j = true) =
        Finset.univ.filter (fun i : Fin N => (j.val % N + N - i.val) % N < N / 2 + 2) := by
      ext i; simp [A]
    rw [this]
    exact hcard_inv (j.val % N) (Nat.mod_lt _ hNpos)
  have hrow : ∀ i : Fin N,
      (Finset.univ.filter (fun j : Fin (N * L) => A i j = true)).card = (N / 2 + 2) * L := by
    intro i
    -- Partition Fin (N * L) into Fin N × Fin L
    let e : Fin (N * L) ≃ Fin N × Fin L :=
      { toFun := fun j => (⟨j.val % N, Nat.mod_lt _ hNpos⟩,
                           ⟨j.val / N, Nat.div_lt_of_lt_mul j.isLt⟩)
        invFun := fun p => ⟨p.1.val + N * p.2.val, by
          have hp1 := p.1.isLt
          have hp2 := p.2.isLt
          have : N * p.2.val + N ≤ N * L := by
            calc N * p.2.val + N = N * (p.2.val + 1) := by ring
              _ ≤ N * L := Nat.mul_le_mul_left N hp2
          omega⟩
        left_inv := fun j => by
          ext; dsimp
          have := Nat.mod_add_div j.val N
          omega
        right_inv := fun p => by
          ext <;> dsimp
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
          · rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt p.1.isLt, zero_add] }
    have hbij : (Finset.univ.filter (fun j : Fin (N * L) => A i j = true)).card =
        ((Finset.univ.filter (fun r : Fin N => (r.val + N - i.val) % N < N / 2 + 2)) ×ˢ
          (Finset.univ : Finset (Fin L))).card := by
      apply Finset.card_bij (fun j _ => e j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, decide_eq_true_eq] at hj
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, e]
        exact hj
      · intro a _ b _ hab
        exact e.injective hab
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, decide_eq_true_eq]
        change ((p.1.val + N * p.2.val) % N + N - i.val) % N < N / 2 + 2
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
        exact hp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    -- Bijection r ↦ (r + N - i) % N on Fin N
    let g : Fin N ≃ Fin N :=
      { toFun := fun r => ⟨(r.val + N - i.val) % N, Nat.mod_lt _ hNpos⟩
        invFun := fun t => ⟨(t.val + i.val) % N, Nat.mod_lt _ hNpos⟩
        left_inv := fun r => by
          ext; dsimp
          have hr := r.isLt; have hi := i.isLt
          by_cases h1 : i.val ≤ r.val
          · have h2 : (r.val + N - i.val) % N = r.val - i.val := by
              calc (r.val + N - i.val) % N = ((r.val - i.val) + N) % N := by congr 1; omega
                _ = (r.val - i.val) % N := Nat.add_mod_right _ _
                _ = r.val - i.val := Nat.mod_eq_of_lt (by omega)
            rw [h2]
            calc (r.val - i.val + i.val) % N = r.val % N := by congr 1; omega
              _ = r.val := Nat.mod_eq_of_lt hr
          · have h2 : (r.val + N - i.val) % N = r.val + N - i.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h2]
            calc (r.val + N - i.val + i.val) % N = (r.val + N) % N := by congr 1; omega
              _ = r.val % N := Nat.add_mod_right _ _
              _ = r.val := Nat.mod_eq_of_lt hr
        right_inv := fun t => by
          ext; dsimp
          have ht := t.isLt; have hi := i.isLt
          by_cases h1 : t.val + i.val < N
          · rw [Nat.mod_eq_of_lt h1]
            calc (t.val + i.val + N - i.val) % N = (t.val + N) % N := by congr 1; omega
              _ = t.val % N := Nat.add_mod_right _ _
              _ = t.val := Nat.mod_eq_of_lt ht
          · have h2 : (t.val + i.val) % N = t.val + i.val - N := by
              calc (t.val + i.val) % N = ((t.val + i.val - N) + N) % N := by congr 1; omega
                _ = (t.val + i.val - N) % N := Nat.add_mod_right _ _
                _ = t.val + i.val - N := Nat.mod_eq_of_lt (by omega)
            rw [h2]
            calc (t.val + i.val - N + N - i.val) % N = t.val % N := by congr 1; omega
              _ = t.val := Nat.mod_eq_of_lt ht }
    have hbij2 : (Finset.univ.filter (fun r : Fin N => (r.val + N - i.val) % N < N / 2 + 2)).card =
        (Finset.univ.filter (fun t : Fin N => t.val < N / 2 + 2)).card := by
      apply Finset.card_bij (fun r _ => g r)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr
      · intro a _ b _ hab; exact g.injective hab
      · intro b hb
        refine ⟨g.symm b, ?_, g.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hgb : (g (g.symm b)).val = b.val := congrArg Fin.val (g.apply_symm_apply b)
        dsimp [g] at hgb ⊢
        rwa [hgb]
    rw [hbij2]
    have hcard_lt : (Finset.univ.filter (fun t : Fin N => t.val < N / 2 + 2)).card = N / 2 + 2 := by
      have himg : Finset.univ.filter (fun t : Fin N => t.val < N / 2 + 2) =
          (Finset.range (N / 2 + 2)).attach.image
            (fun x => (⟨x.val, by have := Finset.mem_range.mp x.prop; omega⟩ : Fin N)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro ht; exact ⟨t.val, ht, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [himg, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    exact hcard_lt
  have hA_cond : ∀ i, β * ((N * L : ℕ) : ℝ) < ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) := by
    intro i
    rw [hrow i]
    have hNL_pos : (0 : ℝ) < (N * L : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hNpos hL)
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have heq : (((N / 2 + 2) * L : ℕ) : ℝ) = (1 / 2 + 2 / (N : ℝ)) * ((N * L : ℕ) : ℝ) := by
      have hhalf : (N / 2 : ℕ) * (2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
      push_cast
      field_simp
      nlinarith
    rw [heq]
    exact mul_lt_mul_of_pos_right hβ hNL_pos
  obtain ⟨S, hSk, hSmaj⟩ := hk A hA_cond
  have hsum_ineq : N * (S.card + 1) ≤ ∑ i : Fin N, 2 * (S.filter (fun j => A i j = true)).card := by
    calc N * (S.card + 1)
        = ∑ _i : Fin N, (S.card + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin N, 2 * (S.filter (fun j => A i j = true)).card := by
          apply Finset.sum_le_sum
          intro i _
          have := hSmaj i
          omega
  have hdouble : ∑ i : Fin N, (S.filter (fun j => A i j = true)).card = S.card * (N / 2 + 2) := by
    calc ∑ i : Fin N, (S.filter (fun j => A i j = true)).card
        = ∑ i : Fin N, ∑ j ∈ S, if A i j = true then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_filter]
      _ = ∑ j ∈ S, ∑ i : Fin N, if A i j = true then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ S, (Finset.univ.filter (fun i : Fin N => A i j = true)).card := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.card_filter]
      _ = ∑ _j ∈ S, (N / 2 + 2) := by
          apply Finset.sum_congr rfl
          intro j _
          exact hcol j
      _ = S.card * (N / 2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum, hdouble] at hsum_ineq
  have hS_bound : N ≤ 4 * S.card := by
    have : 2 * (S.card * (N / 2 + 2)) = S.card * (2 * (N / 2)) + 4 * S.card := by ring
    rw [this, hNeven] at hsum_ineq
    nlinarith
  omega

private noncomputable def gExp (ζ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else (2 : ℝ) ^ (x ^ ζ)

private lemma admissible_gExp {ζ : ℝ} (hζ : 1 ≤ ζ) : admissible (gExp ζ) ζ := by
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · intro x y hxy
    dsimp [gExp]
    split_ifs with hx hy hy
    · exact le_rfl
    · have hy0 : 0 < y := lt_of_not_ge hy
      exact Real.one_le_rpow (by norm_num) (Real.rpow_nonneg hy0.le ζ)
    · linarith
    · have hx0 : 0 < x := lt_of_not_ge hx
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.rpow_le_rpow hx0.le hxy (by linarith))
  · intro n
    dsimp [gExp]
    split_ifs with hn
    · have hn0 : n = 0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg n)
      subst hn0
      simp [Real.zero_rpow (by linarith : ζ ≠ 0)]
    · exact le_rfl
  · intro n hn
    have hnpos : ¬ ((n : ℝ) ≤ 0) := by
      push Not; exact Nat.cast_pos.mpr (by omega)
    dsimp [gExp]
    rw [if_neg hnpos]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ ζ := Real.one_le_rpow hn1 (by linarith)
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ζ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow

private noncomputable def gLin (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else 1 + x

private lemma admissible_gLin {ζ : ℝ} (hζ : 1 ≤ ζ) : admissible gLin ζ := by
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · intro x y hxy
    dsimp [gLin]
    split_ifs with hx hy hy <;> linarith
  · intro n
    dsimp [gLin]
    split_ifs with hn
    · have hn0 : n = 0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg n)
      subst hn0
      simp [Real.zero_rpow (by linarith : ζ ≠ 0)]
    · have hn1 : 1 ≤ n := by
        have : (0 : ℝ) < n := lt_of_not_ge hn
        exact_mod_cast this
      have h1 : (1 + (n : ℝ)) ≤ (2 : ℝ) ^ n := by
        have hnat : ∀ m : ℕ, 1 ≤ m → 1 + m ≤ 2 ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            cases m with
            | zero => norm_num
            | succ k =>
              have := ih (by omega)
              have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
              omega
        exact_mod_cast hnat n hn1
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℝ) ^ ζ) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ ζ := Real.rpow_le_rpow_of_exponent_le hn1R hζ
      linarith
  · intro n hn
    have hnpos : ¬ ((n : ℝ) ≤ 0) := by
      push Not; exact Nat.cast_pos.mpr (by omega)
    dsimp [gLin]
    rw [if_neg hnpos]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

private lemma tendsto_gLin : Filter.Tendsto gLin Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [gLin]
  rw [if_neg (not_le.mpr hx)]
  linarith

private lemma worst_gExp_lower (α ζ : ℝ) (hζ : 1 ≤ ζ) (hζα : ζ ≤ α) (n : ℕ) (hn : 3 ≤ n) :
    2 ^ n ≤ 4 * variableWorst α (gExp ζ) n := by
  unfold variableWorst worst
  set M : ℕ := 2 ^ ⌊(n : ℝ) ^ α⌋₊
  have hnle : n ≤ ⌊(n : ℝ) ^ α⌋₊ := by
    apply Nat.le_floor
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  set L : ℕ := 2 ^ (⌊(n : ℝ) ^ α⌋₊ - n)
  have hML : M = 2 ^ n * L := by
    dsimp [M, L]
    rw [← pow_add, Nat.add_sub_of_le hnle]
  have hLpos : 0 < L := Nat.pow_pos (by norm_num)
  have hβ_lt : 1 / 2 + 1 / gExp ζ n < 1 / 2 + 2 / ((2 ^ n : ℕ) : ℝ) := by
    have hnpos : ¬ ((n : ℝ) ≤ 0) := by push Not; exact Nat.cast_pos.mpr (by omega)
    dsimp [gExp]
    rw [if_neg hnpos]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ζ) := by
      push_cast
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ ζ := Real.rpow_le_rpow_of_exponent_le hn1 hζ
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hg_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ζ) := by positivity
    have h1 : 1 / (2 : ℝ) ^ ((n : ℝ) ^ ζ) ≤ 1 / ((2 ^ n : ℕ) : ℝ) :=
      one_div_le_one_div_of_le h2n_pos hpow
    have h2 : 1 / ((2 ^ n : ℕ) : ℝ) < 2 / ((2 ^ n : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right h2n_pos]; norm_num
    linarith
  have hmem_nonempty : {k : ℕ | ∀ A : Fin (2 ^ n) → Fin M → Bool,
      (∀ i, (1 / 2 + 1 / gExp ζ n) * (M : ℝ) < ((Finset.univ.filter (fun j => A i j = true)).card : ℝ)) →
      ∃ S : Finset (Fin M), S.card ≤ k ∧
        ∀ i, S.card < 2 * (S.filter (fun j => A i j = true)).card}.Nonempty := by
    refine ⟨M, fun A hA => ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin], fun i => ?_⟩⟩
    rw [Finset.card_univ, Fintype.card_fin]
    have hi := hA i
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pow_pos (by norm_num))
    have hg_pos : (0 : ℝ) < gExp ζ n := by
      have := (admissible_gExp hζ).2.2
      obtain ⟨N0, _⟩ := this
      dsimp [gExp]
      split_ifs
      · norm_num
      · positivity
    have hgt : (M : ℝ) < 2 * ((Finset.univ.filter (fun j => A i j = true)).card : ℝ) := by
      have : 0 < 1 / gExp ζ n := by positivity
      nlinarith
    exact_mod_cast hgt
  have hinf := Nat.sInf_mem hmem_nonempty
  -- Transport hinf along Fin M ≃ Fin (2^n * L)
  apply circulant_lower_bound hn hLpos hβ_lt
  intro A hA
  let e : Fin M ≃ Fin (2 ^ n * L) := finCongr hML
  let A' : Fin (2 ^ n) → Fin M → Bool := fun i j => A i (e j)
  have hA' : ∀ i, (1 / 2 + 1 / gExp ζ n) * (M : ℝ) <
      ((Finset.univ.filter (fun j => A' i j = true)).card : ℝ) := by
    intro i
    have hcard : (Finset.univ.filter (fun j : Fin M => A' i j = true)).card =
        (Finset.univ.filter (fun j : Fin (2 ^ n * L) => A i j = true)).card := by
      apply Finset.card_bij (fun j _ => e j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro a _ b _ hab; exact e.injective hab
      · intro b hb
        refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', Equiv.apply_symm_apply] at hb ⊢
        exact hb
    rw [hcard, hML]
    exact hA i
  obtain ⟨S', hS'k, hS'maj⟩ := hinf A' hA'
  refine ⟨S'.map e.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]; exact hS'k
  · intro i
    rw [Finset.card_map]
    have hfilt : ((S'.map e.toEmbedding).filter (fun j => A i j = true)).card =
        (S'.filter (fun j => A' i j = true)).card := by
      apply Finset.card_bij (fun j _ => e.symm j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hj ⊢
        obtain ⟨⟨x, hx, rfl⟩, hAx⟩ := hj
        simpa [A'] using ⟨hx, hAx⟩
      · intro a _ b _ hab; exact e.symm.injective hab
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨e x, ?_, e.symm_apply_apply x⟩
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    rw [hfilt]
    exact hS'maj i

private lemma not_boundedByPower_gExp (α ζ : ℝ) (hζ : 1 ≤ ζ) (hζα : ζ ≤ α) (γ : ℝ) (_hγ : 0 ≤ γ) :
    ¬ boundedByPower (variableWorst α (gExp ζ)) (α * γ) := by
  rintro ⟨K, hK, N0, hN0⟩
  set m : ℕ := ⌈α * γ⌉₊
  have hm_ge : α * γ ≤ (m : ℝ) := Nat.le_ceil _
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ m) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1 : ℝ) < 2)
  have hev := (Metric.tendsto_atTop.mp htend) (1 / (4 * K)) (by positivity)
  obtain ⟨N1, hN1⟩ := hev
  set n : ℕ := max (max N0 N1) 3
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn3 : 3 ≤ n := le_max_right _ _
  have hdist := hN1 n hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hlow := worst_gExp_lower α ζ hζ hζα n hn3
  have hup := hN0 n hn0
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_le : (n : ℝ) ^ (α * γ) ≤ (n : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hm_ge
  have hlowR : (2 : ℝ) ^ n ≤ 4 * (variableWorst α (gExp ζ) n : ℝ) := by exact_mod_cast hlow
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcomb : (2 : ℝ) ^ n ≤ 4 * K * (n : ℝ) ^ m := by nlinarith
  have hdiv : 1 / (4 * K) ≤ (n : ℝ) ^ m / (2 : ℝ) ^ n := by
    rw [div_le_div_iff₀ (by positivity) h2n_pos]
    linarith
  linarith

theorem solution :
    (∀ α : ℝ, 0 < α → ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (fun n => worst n α (3/4)) (α*γ)) ∧
    (∀ α ζ : ℝ, 1 ≤ ζ → ζ ≤ α →
      (¬ ∃ γ : ℝ, 0 ≤ γ ∧ ∀ g, admissible g ζ → boundedByPower (variableWorst α g) (α*γ)) ∧
      (¬ ∀ g, admissible g ζ → ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (variableWorst α g) (α*γ)) ∧
      (¬ ∀ g, admissible g ζ → Filter.Tendsto g Filter.atTop Filter.atTop →
        ∀ δ : ℝ, 0 < δ → dominatesPower (variableWorst α g) (α*δ))) := by
  constructor
  · intro α hα
    refine ⟨1 / α, by positivity, 64, by norm_num, 1, ?_⟩
    intro n hn
    dsimp only
    have hmul : α * (1 / α) = 1 := mul_one_div_cancel hα.ne'
    rw [hmul, Real.rpow_one]
    have hle := worst_le_of_eps n hn α (1 / 4) (by norm_num) (by norm_num)
    have h34 : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
    rw [h34] at hle
    have hfl : (⌊4 * (n : ℝ) / (1 / 4 : ℝ) ^ 2⌋₊ : ℝ) ≤ 4 * (n : ℝ) / (1 / 4 : ℝ) ^ 2 :=
      Nat.floor_le (by positivity)
    have hcast : (worst n α (3 / 4) : ℝ) ≤ (⌊4 * (n : ℝ) / (1 / 4 : ℝ) ^ 2⌋₊ : ℝ) := by
      exact_mod_cast hle
    have h64 : 4 * (n : ℝ) / (1 / 4 : ℝ) ^ 2 = 64 * (n : ℝ) := by ring
    linarith
  · intro α ζ hζ hζα
    have hαpos : 0 < α := by linarith
    have h2 : ¬ ∀ g, admissible g ζ → ∃ γ : ℝ, 0 ≤ γ ∧ boundedByPower (variableWorst α g) (α * γ) := by
      intro hall
      obtain ⟨γ, hγ, hbd⟩ := hall (gExp ζ) (admissible_gExp hζ)
      exact not_boundedByPower_gExp α ζ hζ hζα γ hγ hbd
    refine ⟨?_, h2, ?_⟩
    · rintro ⟨γ, hγ, hall⟩
      exact h2 (fun g hg => ⟨γ, hγ, hall g hg⟩)
    · intro hall
      have hdom := hall gLin (admissible_gLin hζ) tendsto_gLin (3 / α) (by positivity)
      obtain ⟨N0, hN0⟩ := hdom 16 (by norm_num)
      set n : ℕ := max N0 1
      have hn0 : N0 ≤ n := le_max_left _ _
      have hn1 : 1 ≤ n := le_max_right _ _
      have hgt := hN0 n hn0
      have hmul : α * (3 / α) = 3 := by field_simp
      rw [hmul] at hgt
      have hnpos : ¬ ((n : ℝ) ≤ 0) := by push Not; exact Nat.cast_pos.mpr (by omega)
      have hε0 : 0 < 1 / gLin n := by
        dsimp [gLin]; rw [if_neg hnpos]; positivity
      have hε1 : 1 / gLin n ≤ 1 / 2 := by
        dsimp [gLin]; rw [if_neg hnpos]
        have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hup := worst_le_of_eps n hn1 α (1 / gLin n) hε0 hε1
      have hcast : (variableWorst α gLin n : ℝ) ≤ (⌊4 * (n : ℝ) / (1 / gLin n) ^ 2⌋₊ : ℝ) := by
        exact_mod_cast hup
      have hfl : (⌊4 * (n : ℝ) / (1 / gLin n) ^ 2⌋₊ : ℝ) ≤ 4 * (n : ℝ) / (1 / gLin n) ^ 2 :=
        Nat.floor_le (by positivity)
      have hglin : gLin n = 1 + (n : ℝ) := by dsimp [gLin]; rw [if_neg hnpos]
      have hsimp : 4 * (n : ℝ) / (1 / gLin n) ^ 2 = 4 * (n : ℝ) * (1 + (n : ℝ)) ^ 2 := by
        rw [hglin]; field_simp
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hcube : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by norm_cast
      rw [hcube] at hgt
      have hsq : (1 + (n : ℝ)) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
      have hle16 : 4 * (n : ℝ) * (1 + (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ 3 := by
        calc 4 * (n : ℝ) * (1 + (n : ℝ)) ^ 2
            ≤ 4 * (n : ℝ) * (2 * (n : ℝ)) ^ 2 := by nlinarith
          _ = 16 * (n : ℝ) ^ 3 := by ring
      linarith

end OMA.P_mo_234032

theorem OMA.solution : type_of% @OMA.S_mo_234032.main := OMA.P_mo_234032.solution
