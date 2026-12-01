import OMAStatements.S_mo_472616
import Mathlib

open OMA.S_mo_472616

private lemma ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma Gamma_add_nat_div_Gamma {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Real.Gamma (b + m) / Real.Gamma b = (ascPochhammer ℝ m).eval b := by
  induction m with
  | zero =>
    simp [(Real.Gamma_pos_of_pos hb).ne']
  | succ m ih =>
    have hbm : b + m ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hbm, ascPochhammer_succ_eval, ← ih]
    ring

private lemma prod_range_mono_of_one_le {f : ℕ → ℝ} (hf : ∀ i, 1 ≤ f i) {m n : ℕ} (hmn : m ≤ n) :
    ∏ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero =>
    rw [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · rw [Finset.prod_range_succ]
      calc ∏ i ∈ Finset.range m, f i
          ≤ ∏ i ∈ Finset.range n, f i := ih (Nat.lt_succ_iff.mp hlt)
        _ ≤ (∏ i ∈ Finset.range n, f i) * f n :=
          le_mul_of_one_le_right (Finset.prod_nonneg (fun i _ => by linarith [hf i])) (hf n)

private lemma ascPochhammer_ratio_bound {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval c ≤ C * r ^ k := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((a - r * c) / (r - 1))
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hN' : a - r * c ≤ (r - 1) * N := (div_le_iff₀' hr1).mp hN
  let f : ℕ → ℝ := fun i => max (((a + i) / (c + i)) / r) 1
  have hf_ge : ∀ i, 1 ≤ f i := fun i => le_max_right _ _
  have h_ind : ∀ k : ℕ, (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval c ≤
      (∏ i ∈ Finset.range (min k N), f i) * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← div_mul_div_comm]
      have hpos_ratio : 0 ≤ (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval c := by
        exact div_nonneg (ascPochhammer_eval_pos ha k).le (ascPochhammer_eval_pos hc k).le
      have hpos_step : 0 ≤ (a + k) / (c + k) := by positivity
      by_cases hk : k < N
      · have hmin1 : min k N = k := Nat.min_eq_left hk.le
        have hmin2 : min (k + 1) N = k + 1 := Nat.min_eq_left hk
        rw [hmin1] at ih
        rw [hmin2, Finset.prod_range_succ, pow_succ]
        have hstep : (a + k) / (c + k) ≤ f k * r := by
          have hr0 : 0 < r := by linarith
          calc (a + k) / (c + k) = (((a + k) / (c + k)) / r) * r := by field_simp
            _ ≤ f k * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le
        calc ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval c) * ((a + k) / (c + k))
            ≤ ((∏ i ∈ Finset.range k, f i) * r ^ k) * (f k * r) :=
              mul_le_mul ih hstep hpos_step (by positivity)
          _ = ((∏ i ∈ Finset.range k, f i) * f k) * (r ^ k * r) := by ring
      · have hNk : N ≤ k := Nat.le_of_not_lt hk
        have hmin1 : min k N = N := Nat.min_eq_right hNk
        have hmin2 : min (k + 1) N = N := Nat.min_eq_right (Nat.le_succ_of_le hNk)
        rw [hmin1] at ih
        rw [hmin2, pow_succ]
        have hle : a + k ≤ r * (c + k) := by
          have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hNk
          nlinarith
        have hstep : (a + k) / (c + k) ≤ r := (div_le_iff₀ (by positivity : 0 < c + k)).mpr hle
        calc ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval c) * ((a + k) / (c + k))
            ≤ ((∏ i ∈ Finset.range N, f i) * r ^ k) * r :=
              mul_le_mul ih hstep hpos_step (by positivity)
          _ = (∏ i ∈ Finset.range N, f i) * (r ^ k * r) := by ring
  refine ⟨∏ i ∈ Finset.range N, f i, Finset.prod_pos (fun i _ => by linarith [hf_ge i]), ?_⟩
  intro k
  calc (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval c
      ≤ (∏ i ∈ Finset.range (min k N), f i) * r ^ k := h_ind k
    _ ≤ (∏ i ∈ Finset.range N, f i) * r ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact prod_range_mono_of_one_le hf_ge (Nat.min_le_right k N)

private lemma summable_humbert_prod {a b c x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) (hy : 0 < y) :
    Summable (fun p : ℕ × ℕ =>
      ((ascPochhammer ℝ (p.1 + p.2)).eval a * (ascPochhammer ℝ p.1).eval b /
        ((ascPochhammer ℝ (p.1 + p.2)).eval c * (Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))) *
      x ^ p.1 * y ^ p.2) := by
  let r : ℝ := (1 + x⁻¹) / 2
  have hxinv : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hrx0 : 0 < r * x := by positivity
  have hrx1 : r * x < 1 := by
    have : r * x = (x + 1) / 2 := by
      dsimp [r]
      field_simp
    linarith
  let r₂ : ℝ := (1 + (r * x)⁻¹) / 2
  have hrxinv : 1 < (r * x)⁻¹ := one_lt_inv₀ hrx0 |>.mpr hrx1
  have hr₂1 : 1 < r₂ := by dsimp [r₂]; linarith
  have hq0 : 0 < r * r₂ * x := by positivity
  have hq1 : r * r₂ * x < 1 := by
    have : r * r₂ * x = (r * x + 1) / 2 := by
      dsimp [r₂]
      field_simp
    linarith
  obtain ⟨C₀, hC₀, hB₀⟩ := ascPochhammer_ratio_bound ha hc hr1
  obtain ⟨C₁, hC₁, hB₁⟩ := ascPochhammer_ratio_bound hb one_pos hr₂1
  have h_maj_sum : Summable (fun p : ℕ × ℕ =>
      (C₀ * C₁) * ((r * r₂ * x) ^ p.1 * ((r * y) ^ p.2 / (Nat.factorial p.2 : ℝ)))) := by
    apply Summable.mul_left
    rw [summable_prod_of_nonneg]
    · constructor
      · intro m
        dsimp only
        exact (Real.summable_pow_div_factorial (r * y)).mul_left _
      · have : (fun m : ℕ => ∑' n : ℕ, (r * r₂ * x) ^ m * ((r * y) ^ n / (Nat.factorial n : ℝ))) =
            fun m => (r * r₂ * x) ^ m * (∑' n : ℕ, (r * y) ^ n / (Nat.factorial n : ℝ)) := by
          ext m
          exact tsum_mul_left
        rw [this]
        exact (summable_geometric_of_lt_one hq0.le hq1).mul_right _
    · intro p
      positivity
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) h_maj_sum
  · have h1 := ascPochhammer_eval_pos ha (p.1 + p.2)
    have h2 := ascPochhammer_eval_pos hb p.1
    have h3 := ascPochhammer_eval_pos hc (p.1 + p.2)
    positivity
  · have hfac1 : (Nat.factorial p.1 : ℝ) = (ascPochhammer ℝ p.1).eval 1 := by
      rw [Nat.cast_factorial]
    have h_eq : ((ascPochhammer ℝ (p.1 + p.2)).eval a * (ascPochhammer ℝ p.1).eval b /
          ((ascPochhammer ℝ (p.1 + p.2)).eval c * (Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))) *
          x ^ p.1 * y ^ p.2 =
        ((ascPochhammer ℝ (p.1 + p.2)).eval a / (ascPochhammer ℝ (p.1 + p.2)).eval c) *
          ((ascPochhammer ℝ p.1).eval b / (ascPochhammer ℝ p.1).eval 1) *
          (x ^ p.1 * (y ^ p.2 / (Nat.factorial p.2 : ℝ))) := by
      rw [hfac1]
      ring
    rw [h_eq]
    have hB0p := hB₀ (p.1 + p.2)
    have hB1p := hB₁ p.1
    have hnonneg1 : 0 ≤ (ascPochhammer ℝ (p.1 + p.2)).eval a / (ascPochhammer ℝ (p.1 + p.2)).eval c :=
      div_nonneg (ascPochhammer_eval_pos ha _).le (ascPochhammer_eval_pos hc _).le
    have hnonneg2 : 0 ≤ (ascPochhammer ℝ p.1).eval b / (ascPochhammer ℝ p.1).eval 1 :=
      div_nonneg (ascPochhammer_eval_pos hb _).le (ascPochhammer_eval_pos one_pos _).le
    have hmul : ((ascPochhammer ℝ (p.1 + p.2)).eval a / (ascPochhammer ℝ (p.1 + p.2)).eval c) *
          ((ascPochhammer ℝ p.1).eval b / (ascPochhammer ℝ p.1).eval 1) ≤
        (C₀ * r ^ (p.1 + p.2)) * (C₁ * r₂ ^ p.1) :=
      mul_le_mul hB0p hB1p hnonneg2 (by positivity)
    calc ((ascPochhammer ℝ (p.1 + p.2)).eval a / (ascPochhammer ℝ (p.1 + p.2)).eval c) *
          ((ascPochhammer ℝ p.1).eval b / (ascPochhammer ℝ p.1).eval 1) *
          (x ^ p.1 * (y ^ p.2 / (Nat.factorial p.2 : ℝ)))
        ≤ ((C₀ * r ^ (p.1 + p.2)) * (C₁ * r₂ ^ p.1)) *
            (x ^ p.1 * (y ^ p.2 / (Nat.factorial p.2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (C₀ * C₁) * ((r * r₂ * x) ^ p.1 * ((r * y) ^ p.2 / (Nat.factorial p.2 : ℝ))) := by
          rw [pow_add, mul_pow, mul_pow, mul_pow]
          ring

private def diagEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨m, hm⟩⟩
    have hmk : m + (k - m) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
    exact Sigma.ext hmk ((Fin.heq_ext_iff (congrArg (· + 1) hmk)).mpr rfl)
  right_inv p := by
    rcases p with ⟨m, n⟩
    ext <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_472616.main := by
  intro a b c x y ha hb hc hx0 hx1 hy
  let term : ℕ → ℕ → ℝ := fun m n =>
    ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval b /
      ((ascPochhammer ℝ (m + n)).eval c * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
    x ^ m * y ^ n
  have hsum_prod : Summable (fun p : ℕ × ℕ => term p.1 p.2) :=
    summable_humbert_prod ha hb hc hx0 hx1 hy
  have hsum_sigma : Summable (fun p : Σ k : ℕ, Fin (k + 1) => term (diagEquiv p).1 (diagEquiv p).2) :=
    (Equiv.summable_iff diagEquiv).mpr hsum_prod
  have hsum_k : Summable (fun k : ℕ => ∑' m : Fin (k + 1), term m.val (k - m.val)) :=
    hsum_sigma.sigma
  let F : ℕ → ℝ → ℝ := fun k s =>
    s ^ (b - 1) * Real.exp (-s) *
      (((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ))) *
        (x * s + y) ^ k)
  have hF_int : ∀ k : ℕ, MeasureTheory.IntegrableOn (F k) (Set.Ioi 0) := by
    intro k
    have h_eq : Set.EqOn (F k)
        (fun s => ∑ m ∈ Finset.range (k + 1),
          ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
            (k.choose m : ℝ) * x ^ m * y ^ (k - m)) *
            (Real.exp (-s) * s ^ (b + m - 1))) (Set.Ioi 0) := by
      intro s hs
      have hs0 : 0 < s := hs
      dsimp [F]
      rw [add_pow]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [mul_pow, ← Real.rpow_natCast s m]
      have hpow : s ^ (b - 1) * s ^ (m : ℝ) = s ^ (b + (m : ℝ) - 1) := by
        rw [← Real.rpow_add hs0]
        ring_nf
      calc s ^ (b - 1) * Real.exp (-s) *
            ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
              ((x ^ m * s ^ (m : ℝ)) * y ^ (k - m) * (k.choose m : ℝ)))
          = ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
              (k.choose m : ℝ) * x ^ m * y ^ (k - m)) *
              (Real.exp (-s) * (s ^ (b - 1) * s ^ (m : ℝ))) := by ring
        _ = ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
              (k.choose m : ℝ) * x ^ m * y ^ (k - m)) *
              (Real.exp (-s) * s ^ (b + (m : ℝ) - 1)) := by rw [hpow]
    rw [MeasureTheory.integrableOn_congr_fun h_eq measurableSet_Ioi]
    apply MeasureTheory.integrable_finsetSum
    intro m _
    exact (Real.GammaIntegral_convergent (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg m))).const_mul _
  have hF_eval : ∀ k : ℕ,
      (Real.Gamma b)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), F k s =
        ∑' m : Fin (k + 1), term m.val (k - m.val) := by
    intro k
    have h_eq : Set.EqOn (F k)
        (fun s => ∑ m ∈ Finset.range (k + 1),
          ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
            (k.choose m : ℝ) * x ^ m * y ^ (k - m)) *
            (Real.exp (-s) * s ^ (b + (m : ℝ) - 1))) (Set.Ioi 0) := by
      intro s hs
      have hs0 : 0 < s := hs
      dsimp [F]
      rw [add_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [mul_pow, ← Real.rpow_natCast s m]
      have hpow : s ^ (b - 1) * s ^ (m : ℝ) = s ^ (b + (m : ℝ) - 1) := by
        rw [← Real.rpow_add hs0]
        ring_nf
      calc s ^ (b - 1) * Real.exp (-s) *
            ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
              ((x ^ m * s ^ (m : ℝ)) * y ^ (k - m) * (k.choose m : ℝ)))
          = ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
              (k.choose m : ℝ) * x ^ m * y ^ (k - m)) *
              (Real.exp (-s) * (s ^ (b - 1) * s ^ (m : ℝ))) := by ring
        _ = ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
              (k.choose m : ℝ) * x ^ m * y ^ (k - m)) *
              (Real.exp (-s) * s ^ (b + (m : ℝ) - 1)) := by rw [hpow]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq]
    rw [MeasureTheory.integral_finsetSum _ (fun m _ =>
      (Real.GammaIntegral_convergent (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg m))).const_mul _)]
    rw [Finset.mul_sum, tsum_fintype, Fin.sum_univ_eq_sum_range (fun m => term m (k - m))]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [MeasureTheory.integral_const_mul]
    rw [← Real.Gamma_eq_integral (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg m))]
    have hchoose : (k.choose m : ℝ) =
        (Nat.factorial k : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (k - m) : ℝ)) := by
      have h1 : k.choose m * Nat.factorial m * Nat.factorial (k - m) = Nat.factorial k :=
        Nat.choose_mul_factorial_mul_factorial hmk
      have h2 : (k.choose m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial (k - m) : ℝ)) =
          (Nat.factorial k : ℝ) := by
        rw [← mul_assoc]
        exact_mod_cast h1
      have hden : (Nat.factorial m : ℝ) * (Nat.factorial (k - m) : ℝ) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hden h2
    have hmk_add : m + (k - m) = k := Nat.add_sub_of_le hmk
    have hG : Real.Gamma (b + m) / Real.Gamma b = (ascPochhammer ℝ m).eval b :=
      Gamma_add_nat_div_Gamma hb m
    have hc_ne : (ascPochhammer ℝ k).eval c ≠ 0 := (ascPochhammer_eval_pos hc k).ne'
    have hfac_k : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hfac_m : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    have hfac_km : (Nat.factorial (k - m) : ℝ) ≠ 0 := by positivity
    dsimp [term]
    rw [hmk_add, hchoose]
    calc (Real.Gamma b)⁻¹ *
          (((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * (Nat.factorial k : ℝ)) *
            ((Nat.factorial k : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (k - m) : ℝ))) *
            x ^ m * y ^ (k - m)) * Real.Gamma (b + m))
        = ((ascPochhammer ℝ k).eval a * (Real.Gamma (b + m) / Real.Gamma b) /
            ((ascPochhammer ℝ k).eval c * (Nat.factorial m : ℝ) * (Nat.factorial (k - m) : ℝ))) *
            x ^ m * y ^ (k - m) := by
          field_simp
      _ = ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ m).eval b /
            ((ascPochhammer ℝ k).eval c * (Nat.factorial m : ℝ) * (Nat.factorial (k - m) : ℝ))) *
            x ^ m * y ^ (k - m) := by rw [hG]
  have hF_norm : Summable (fun k : ℕ => ∫ s in Set.Ioi (0 : ℝ), ‖F k s‖) := by
    have h_eq_norm : ∀ k : ℕ,
        ∫ s in Set.Ioi (0 : ℝ), ‖F k s‖ = Real.Gamma b * ∑' m : Fin (k + 1), term m.val (k - m.val) := by
      intro k
      have h_nonneg : Set.EqOn (fun s => ‖F k s‖) (F k) (Set.Ioi 0) := by
        intro s hs
        have hs0 : 0 < s := hs
        have hF_nonneg : 0 ≤ F k s := by
          dsimp [F]
          have h1 := ascPochhammer_eval_pos ha k
          have h2 := ascPochhammer_eval_pos hc k
          positivity
        exact Real.norm_of_nonneg hF_nonneg
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_nonneg]
      rw [← hF_eval k, ← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hb).ne', one_mul]
    simp_rw [h_eq_norm]
    exact hsum_k.mul_left _
  have h_interchange :
      ∑' k : ℕ, ∫ s in Set.Ioi (0 : ℝ), F k s =
        ∫ s in Set.Ioi (0 : ℝ), ∑' k : ℕ, F k s :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm
  have h_tsum_F : ∀ s : ℝ, ∑' k : ℕ, F k s =
      s ^ (b - 1) * Real.exp (-s) * confluentHypergeometric a c (x * s + y) := by
    intro s
    simp only [F, confluentHypergeometric]
    exact tsum_mul_left
  simp_rw [h_tsum_F] at h_interchange
  rw [← h_interchange, ← tsum_mul_left]
  simp_rw [hF_eval]
  change ∑' (k : ℕ) (m : Fin (k + 1)), term (diagEquiv ⟨k, m⟩).1 (diagEquiv ⟨k, m⟩).2 =
    humbertPhi1 a b c x y
  rw [← hsum_sigma.tsum_sigma]
  rw [Equiv.tsum_eq diagEquiv (fun p : ℕ × ℕ => term p.1 p.2)]
  rw [hsum_prod.tsum_prod]
  rfl
