import OMAStatements.S_mo_369186

open Filter Topology

section

private lemma ultrametric_norm_sum_le {ι E : Type*} [NormedAddCommGroup E]
    [IsUltrametricDist E] (s : Finset ι) (f : ι → E) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma ultrametric_norm_tsum_le {ι E : Type*} [NormedAddCommGroup E]
    [IsUltrametricDist E] (f : ι → E) (hf : Summable f) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C) : ‖∑' i, f i‖ ≤ C := by
  have ht := (continuous_norm.tendsto _).comp hf.hasSum
  exact le_of_tendsto ht
    (Filter.Eventually.of_forall fun s => ultrametric_norm_sum_le s f C hC fun i _ => h i)

private lemma padicComplex_norm_int_le_one (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ‖(z : ℂ_[p])‖ ≤ 1 := by
  have hz : (z : ℂ_[p]) = ((z : ℚ_[p]) : ℂ_[p]) := (map_intCast (algebraMap ℚ_[p] ℂ_[p]) z).symm
  rw [hz, PadicComplex.norm_extends']
  exact Padic.norm_int_le_one z

private lemma padicComplex_norm_nat_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using padicComplex_norm_int_le_one p (n : ℤ)

private lemma padicComplex_norm_p (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have hp : (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) := (map_natCast (algebraMap ℚ_[p] ℂ_[p]) p).symm
  rw [hp, PadicComplex.norm_extends', Padic.norm_p]

private lemma padicComplex_norm_nat_eq_one_of_not_dvd (p : ℕ) [hp : Fact p.Prime]
    {k : ℕ} (hk : ¬ p ∣ k) : ‖(k : ℂ_[p])‖ = 1 := by
  have hcop : IsCoprime (p : ℤ) (k : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hp.1.coprime_iff_not_dvd.mpr hk
  rcases hcop with ⟨a, b, hab⟩
  have h1 : (1 : ℂ_[p]) = (a : ℂ_[p]) * (p : ℂ_[p]) + (b : ℂ_[p]) * (k : ℂ_[p]) := by
    exact_mod_cast hab.symm
  have hp_lt : (p : ℝ)⁻¹ < 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.one_lt
    exact inv_lt_one_of_one_lt₀ this
  have hap : ‖(a : ℂ_[p]) * (p : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, padicComplex_norm_p]
    exact mul_le_of_le_one_left (by positivity) (padicComplex_norm_int_le_one p a)
  have hle1 : (1 : ℝ) ≤ max ‖(a : ℂ_[p]) * (p : ℂ_[p])‖ ‖(b : ℂ_[p]) * (k : ℂ_[p])‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ_[p])‖ := norm_one.symm
      _ = ‖(a : ℂ_[p]) * (p : ℂ_[p]) + (b : ℂ_[p]) * (k : ℂ_[p])‖ := by rw [← h1]
      _ ≤ max ‖(a : ℂ_[p]) * (p : ℂ_[p])‖ ‖(b : ℂ_[p]) * (k : ℂ_[p])‖ :=
          IsUltrametricDist.norm_add_le_max _ _
  have hbk : 1 ≤ ‖(b : ℂ_[p]) * (k : ℂ_[p])‖ := by
    rcases le_max_iff.mp hle1 with h | h
    · linarith
    · exact h
  have hk_ge : 1 ≤ ‖(k : ℂ_[p])‖ := by
    calc (1 : ℝ) ≤ ‖(b : ℂ_[p]) * (k : ℂ_[p])‖ := hbk
      _ = ‖(b : ℂ_[p])‖ * ‖(k : ℂ_[p])‖ := norm_mul _ _
      _ ≤ 1 * ‖(k : ℂ_[p])‖ :=
          mul_le_mul_of_nonneg_right (padicComplex_norm_int_le_one p b) (norm_nonneg _)
      _ = ‖(k : ℂ_[p])‖ := one_mul _
  exact le_antisymm (padicComplex_norm_nat_le_one p k) hk_ge

private lemma pow_mul_dvd_factorial (p k : ℕ) (hp0 : 0 < p) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul_pos : 0 < p * (k + 1) := Nat.mul_pos hp0 (Nat.succ_pos k)
    have h_le : p * k ≤ p * (k + 1) - 1 := by
      have : p * (k + 1) = p * k + p := Nat.mul_succ p k
      omega
    have hd1 : p ^ k ∣ (p * (k + 1) - 1).factorial :=
      ih.trans (Nat.factorial_dvd_factorial h_le)
    have hd2 : p ∣ p * (k + 1) := dvd_mul_right p (k + 1)
    have hfact : (p * (k + 1)).factorial = p * (k + 1) * (p * (k + 1) - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hmul_pos, Nat.factorial_succ, Nat.sub_add_cancel hmul_pos]
    rw [pow_succ', hfact]
    exact mul_dvd_mul hd2 hd1

private lemma pow_div_dvd_factorial (p n : ℕ) (hp0 : 0 < p) : p ^ (n / p) ∣ n.factorial :=
  (pow_mul_dvd_factorial p (n / p) hp0).trans (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))

private lemma padicComplex_norm_factorial_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ‖(n.factorial : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ (n / p) := by
  obtain ⟨m, hm⟩ := pow_div_dvd_factorial p n hp.1.pos
  have hcast : (n.factorial : ℂ_[p]) = (p : ℂ_[p]) ^ (n / p) * (m : ℂ_[p]) := by
    exact_mod_cast hm
  rw [hcast, norm_mul, norm_pow, padicComplex_norm_p]
  exact mul_le_of_le_one_right (by positivity) (padicComplex_norm_nat_le_one p m)

private lemma summable_inv_pow_div (p : ℕ) [hp : Fact p.Prime] :
    Summable (fun n : ℕ => (p : ℝ)⁻¹ ^ (n / p)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  have hr_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  have hblock : ∀ N : ℕ,
      ∑ n ∈ Finset.range (p * N), (p : ℝ)⁻¹ ^ (n / p) =
        (p : ℝ) * ∑ k ∈ Finset.range N, (p : ℝ)⁻¹ ^ k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∑ x ∈ Finset.range p, (p : ℝ)⁻¹ ^ ((p * N + x) / p) =
          ∑ _x ∈ Finset.range p, (p : ℝ)⁻¹ ^ N := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x < p := Finset.mem_range.mp hx
        rw [Nat.mul_add_div hp.1.pos, Nat.div_eq_of_lt hx', add_zero]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine summable_of_sum_range_le (c := (p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹) (fun _ => by positivity) (fun N => ?_)
  have hle_mul : N ≤ p * N := Nat.le_mul_of_pos_left N hp.1.pos
  calc ∑ n ∈ Finset.range N, (p : ℝ)⁻¹ ^ (n / p)
      ≤ ∑ n ∈ Finset.range (p * N), (p : ℝ)⁻¹ ^ (n / p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_mul) (fun _ _ _ => by positivity)
    _ = (p : ℝ) * ∑ k ∈ Finset.range N, (p : ℝ)⁻¹ ^ k := hblock N
    _ ≤ (p : ℝ) * (1 - (p : ℝ)⁻¹)⁻¹ := by
        gcongr
        exact sum_le_hasSum (Finset.range N) (fun _ _ => by positivity)
          (hasSum_geometric_of_lt_one hr_nonneg hr_lt)

private lemma norm_pow_sub_pow_le {E : Type*} [NormedField E] [IsUltrametricDist E]
    {w z : E} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - z ^ n‖ ≤ ‖w - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : w ^ (n + 1) - z ^ (n + 1) = w * (w ^ n - z ^ n) + z ^ n * (w - z) := by ring
    rw [hid]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma norm_pow_taylor_le (p : ℕ) [Fact p.Prime]
    {w z : ℂ_[p]} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - z ^ n - (n : ℂ_[p]) * z ^ (n - 1) * (w - z)‖ ≤ ‖w - z‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hid : w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ_[p]) * z ^ (m + 1) * (w - z) =
          w * (w ^ (m + 1) - z ^ (m + 1) - ((m + 1 : ℕ) : ℂ_[p]) * z ^ m * (w - z)) +
          ((m + 1 : ℕ) : ℂ_[p]) * z ^ m * (w - z) ^ 2 := by
        push_cast
        ring
      rw [Nat.add_sub_cancel, hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ih
      · rw [norm_mul, norm_mul, norm_pow]
        have h1 : ‖((m + 1 : ℕ) : ℂ_[p])‖ * ‖z‖ ^ m ≤ 1 :=
          mul_le_one₀ (padicComplex_norm_nat_le_one p (m + 1)) (by positivity)
            (pow_le_one₀ (norm_nonneg _) hz)
        rw [← norm_pow (w - z) 2]
        exact mul_le_of_le_one_left (norm_nonneg _) h1

private lemma poly_deriv_identity (p : ℕ) [Fact p.Prime] : ∀ M : ℕ, 1 ≤ M → ∀ z : ℂ_[p],
    z ^ 2 * (∑ n ∈ Finset.range M, ((n * n.factorial : ℕ) : ℂ_[p]) * z ^ (n - 1)) +
      (z - 1) * (∑ n ∈ Finset.range M, (n.factorial : ℂ_[p]) * z ^ n) =
    -1 + (M : ℂ_[p]) * ((M - 1).factorial : ℂ_[p]) * z ^ M := by
  intro M hM z
  induction M with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero => simp; ring
    | succ k =>
      have hk := ih (by omega)
      set S1 := ∑ n ∈ Finset.range (k + 1), ((n * n.factorial : ℕ) : ℂ_[p]) * z ^ (n - 1)
      set S2 := ∑ n ∈ Finset.range (k + 1), (n.factorial : ℂ_[p]) * z ^ n
      have hS1 : ∑ n ∈ Finset.range (k + 2), ((n * n.factorial : ℕ) : ℂ_[p]) * z ^ (n - 1) =
          S1 + (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) * z ^ (k + 1 - 1) :=
        Finset.sum_range_succ _ (k + 1)
      have hS2 : ∑ n ∈ Finset.range (k + 2), (n.factorial : ℂ_[p]) * z ^ n =
          S2 + ((k + 1).factorial : ℂ_[p]) * z ^ (k + 1) :=
        Finset.sum_range_succ _ (k + 1)
      rw [hS1, hS2]
      have hpow : z ^ 2 * (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) * z ^ (k + 1 - 1) =
          (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) * z ^ (k + 2) := by
        rw [Nat.add_sub_cancel]
        ring
      have hfact : ((k + 1).factorial : ℂ_[p]) = ((k + 1 : ℕ) : ℂ_[p]) * (k.factorial : ℂ_[p]) := by
        exact_mod_cast Nat.factorial_succ k
      have hk' : z ^ 2 * S1 + (z - 1) * S2 =
          -1 + ((k + 1 : ℕ) : ℂ_[p]) * (k.factorial : ℂ_[p]) * z ^ (k + 1) := by
        simpa [S1, S2] using hk
      calc z ^ 2 * (S1 + (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) * z ^ (k + 1 - 1)) +
            (z - 1) * (S2 + ((k + 1).factorial : ℂ_[p]) * z ^ (k + 1))
          = (z ^ 2 * S1 + (z - 1) * S2) +
              z ^ 2 * (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) * z ^ (k + 1 - 1) +
              (z - 1) * ((k + 1).factorial : ℂ_[p]) * z ^ (k + 1) := by ring
        _ = -1 + ((k + 1 : ℕ) : ℂ_[p]) * (k.factorial : ℂ_[p]) * z ^ (k + 1) +
              (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) * z ^ (k + 2) +
              (z - 1) * ((k + 1).factorial : ℂ_[p]) * z ^ (k + 1) := by rw [hk', hpow]
        _ = -1 + ((k + 2 : ℕ) : ℂ_[p]) * ((k + 1).factorial : ℂ_[p]) * z ^ (k + 2) := by
            have hzero : ((k + 1 : ℕ) : ℂ_[p]) * (k.factorial : ℂ_[p]) -
                ((k + 1).factorial : ℂ_[p]) = 0 := by
              rw [hfact]; ring
            have hcomb : (((k + 1) * (k + 1).factorial : ℕ) : ℂ_[p]) +
                ((k + 1).factorial : ℂ_[p]) -
                ((k + 2 : ℕ) : ℂ_[p]) * ((k + 1).factorial : ℂ_[p]) = 0 := by
              simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
              ring
            linear_combination hzero * z ^ (k + 1) + hcomb * z ^ (k + 2)

end

theorem OMA.solution : type_of% @OMA.S_mo_369186.main := by
  intro p hp
  have hp_prime : Nat.Prime p := hp.1
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hq_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hq_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  let Ppoly : Polynomial ℂ_[p] :=
    ∑ n ∈ Finset.range p, Polynomial.C (n.factorial : ℂ_[p]) * Polynomial.X ^ n
  have hP_deg : Ppoly.degree ≠ 0 := by
    have hcoeff : Ppoly.coeff (p - 1) = ((p - 1).factorial : ℂ_[p]) := by
      simp only [Ppoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (p - 1)]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_range.mpr (Nat.sub_lt hp_prime.pos Nat.one_pos))
    have hne : Ppoly.coeff (p - 1) ≠ 0 := by
      rw [hcoeff]
      exact_mod_cast (Nat.factorial_pos (p - 1)).ne'
    have hdeg_ge : (p - 1 : ℕ) ≤ Ppoly.natDegree := Polynomial.le_natDegree_of_ne_zero hne
    have hpos_deg : 0 < Ppoly.natDegree := lt_of_lt_of_le (Nat.sub_pos_of_lt hp_prime.one_lt) hdeg_ge
    intro h0
    have hnat0 : Ppoly.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨z₀, hz₀_root⟩ := IsAlgClosed.exists_root Ppoly hP_deg
  let Peval (z : ℂ_[p]) : ℂ_[p] := ∑ n ∈ Finset.range p, (n.factorial : ℂ_[p]) * z ^ n
  let dP (z : ℂ_[p]) : ℂ_[p] := ∑ n ∈ Finset.range p, ((n * n.factorial : ℕ) : ℂ_[p]) * z ^ (n - 1)
  have hz₀_eval : Peval z₀ = 0 := by
    simpa [Ppoly, Peval, Polynomial.IsRoot, Polynomial.eval_finsetSum] using hz₀_root
  have hnorm_lead : ‖((p - 1).factorial : ℂ_[p])‖ = 1 := by
    apply padicComplex_norm_nat_eq_one_of_not_dvd p
    rw [hp_prime.dvd_factorial]
    omega
  have hz₀_norm : ‖z₀‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz_tail : ‖∑ n ∈ Finset.range (p - 1), ((n + 1).factorial : ℂ_[p]) * z₀ ^ (n + 1)‖ < 1 := by
        by_cases h0 : ‖z₀‖ = 0
        · have hz0 : z₀ = 0 := norm_eq_zero.mp h0
          subst hz0
          simp
        have hpos : 0 < ‖z₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        refine (ultrametric_norm_sum_le (Finset.range (p - 1)) _ ‖z₀‖ (norm_nonneg _) ?_).trans_lt hlt
        intro n _
        rw [norm_mul, norm_pow]
        calc ‖((n + 1).factorial : ℂ_[p])‖ * ‖z₀‖ ^ (n + 1)
            ≤ 1 * ‖z₀‖ ^ (n + 1) :=
              mul_le_mul_of_nonneg_right (padicComplex_norm_nat_le_one p _) (by positivity)
          _ = ‖z₀‖ ^ (n + 1) := one_mul _
          _ ≤ ‖z₀‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hlt.le (Nat.succ_pos n)
          _ = ‖z₀‖ := pow_one _
      have hsplit : Peval z₀ = 1 + ∑ n ∈ Finset.range (p - 1), ((n + 1).factorial : ℂ_[p]) * z₀ ^ (n + 1) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_prime.pos).symm
        calc Peval z₀
            = ∑ n ∈ Finset.range ((p - 1) + 1), (n.factorial : ℂ_[p]) * z₀ ^ n := by rw [← hp1]
          _ = (Nat.factorial 0 : ℂ_[p]) * z₀ ^ 0 +
                ∑ n ∈ Finset.range (p - 1), ((n + 1).factorial : ℂ_[p]) * z₀ ^ (n + 1) :=
              (Finset.sum_range_succ' _ (p - 1)).trans (add_comm _ _)
          _ = 1 + ∑ n ∈ Finset.range (p - 1), ((n + 1).factorial : ℂ_[p]) * z₀ ^ (n + 1) := by simp
      rw [hz₀_eval] at hsplit
      have heq : ∑ n ∈ Finset.range (p - 1), ((n + 1).factorial : ℂ_[p]) * z₀ ^ (n + 1) = -1 := by
        linear_combination -hsplit
      rw [heq, norm_neg, norm_one] at hz_tail
      exact lt_irrefl (1 : ℝ) hz_tail
    · have hsplit : Peval z₀ = (∑ n ∈ Finset.range (p - 1), (n.factorial : ℂ_[p]) * z₀ ^ n) +
          ((p - 1).factorial : ℂ_[p]) * z₀ ^ (p - 1) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_prime.pos).symm
        calc Peval z₀
            = ∑ n ∈ Finset.range ((p - 1) + 1), (n.factorial : ℂ_[p]) * z₀ ^ n := by rw [← hp1]
          _ = (∑ n ∈ Finset.range (p - 1), (n.factorial : ℂ_[p]) * z₀ ^ n) +
                ((p - 1).factorial : ℂ_[p]) * z₀ ^ (p - 1) :=
              Finset.sum_range_succ _ (p - 1)
      rw [hz₀_eval] at hsplit
      have heq : ((p - 1).factorial : ℂ_[p]) * z₀ ^ (p - 1) =
          -(∑ n ∈ Finset.range (p - 1), (n.factorial : ℂ_[p]) * z₀ ^ n) := by
        linear_combination -hsplit
      have h_lhs : ‖((p - 1).factorial : ℂ_[p]) * z₀ ^ (p - 1)‖ = ‖z₀‖ ^ (p - 1) := by
        rw [norm_mul, norm_pow, hnorm_lead, one_mul]
      have h_rhs : ‖-(∑ n ∈ Finset.range (p - 1), (n.factorial : ℂ_[p]) * z₀ ^ n)‖ ≤ ‖z₀‖ ^ (p - 2) := by
        rw [norm_neg]
        refine ultrametric_norm_sum_le (Finset.range (p - 1)) _ (‖z₀‖ ^ (p - 2)) (by positivity) ?_
        intro n hn
        have hn' : n ≤ p - 2 := by have := Finset.mem_range.mp hn; omega
        rw [norm_mul, norm_pow]
        calc ‖(n.factorial : ℂ_[p])‖ * ‖z₀‖ ^ n
            ≤ 1 * ‖z₀‖ ^ n := mul_le_mul_of_nonneg_right (padicComplex_norm_nat_le_one p _) (by positivity)
          _ = ‖z₀‖ ^ n := one_mul _
          _ ≤ ‖z₀‖ ^ (p - 2) := pow_le_pow_right₀ hgt.le hn'
      rw [heq] at h_lhs
      have h_lt : ‖z₀‖ ^ (p - 2) < ‖z₀‖ ^ (p - 1) := by
        have hlt_exp : p - 2 < p - 1 := by omega
        exact pow_lt_pow_right₀ hgt hlt_exp
      linarith
  have hdP_z₀ : ‖dP z₀‖ = 1 := by
    have hid := poly_deriv_identity p p hp_prime.pos z₀
    have hid' : z₀ ^ 2 * dP z₀ + 1 = (p : ℂ_[p]) * ((p - 1).factorial : ℂ_[p]) * z₀ ^ p := by
      have h1 : Peval z₀ = 0 := hz₀_eval
      dsimp only [Peval, dP] at h1 hid ⊢
      rw [h1, mul_zero, add_zero] at hid
      linear_combination hid
    have hnorm_rhs : ‖z₀ ^ 2 * dP z₀ + 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [hid', norm_mul, norm_mul, norm_pow, padicComplex_norm_p, hz₀_norm, one_pow, mul_one]
      exact mul_le_of_le_one_right hq_nonneg (padicComplex_norm_nat_le_one p _)
    have hne_norm : ‖z₀ ^ 2 * dP z₀ + 1‖ ≠ ‖(-1 : ℂ_[p])‖ := by
      rw [norm_neg, norm_one]
      exact hnorm_rhs.trans_lt hq_lt1 |>.ne
    have h_eq : ‖z₀ ^ 2 * dP z₀‖ = 1 := by
      have hsplit : z₀ ^ 2 * dP z₀ = (z₀ ^ 2 * dP z₀ + 1) + (-1 : ℂ_[p]) := by ring
      rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm, norm_neg, norm_one]
      exact max_eq_right (hnorm_rhs.trans hq_lt1.le)
    rw [norm_mul, norm_pow, hz₀_norm, one_pow, one_mul] at h_eq
    exact h_eq
  have hdP_ne : dP z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdP_z₀
    norm_num at hdP_z₀
  let term (z : ℂ_[p]) (n : ℕ) : ℂ_[p] := (n.factorial : ℂ_[p]) * z ^ n
  have hterm_summable : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → Summable (term z) := by
    intro z hz
    refine Summable.of_norm_bounded (summable_inv_pow_div p) (fun n => ?_)
    dsimp only [term]
    rw [norm_mul, norm_pow]
    calc ‖(n.factorial : ℂ_[p])‖ * ‖z‖ ^ n
        ≤ (p : ℝ)⁻¹ ^ (n / p) * 1 :=
          mul_le_mul (padicComplex_norm_factorial_le p n) (pow_le_one₀ (norm_nonneg _) hz)
            (by positivity) (by positivity)
      _ = (p : ℝ)⁻¹ ^ (n / p) := mul_one _
  let f (z : ℂ_[p]) : ℂ_[p] := ∑' n : ℕ, term z n
  have hf_sub_le : ∀ w z : ℂ_[p], ‖w‖ ≤ 1 → ‖z‖ ≤ 1 → ‖f w - f z‖ ≤ ‖w - z‖ := by
    intro w z hw hz
    have hsw := hterm_summable w hw
    have hsz := hterm_summable z hz
    rw [show f w - f z = ∑' n : ℕ, (term w n - term z n) from (hsw.tsum_sub hsz).symm]
    refine ultrametric_norm_tsum_le _ (hsw.sub hsz) ‖w - z‖ (norm_nonneg _) (fun n => ?_)
    dsimp only [term]
    rw [← mul_sub, norm_mul]
    calc ‖(n.factorial : ℂ_[p])‖ * ‖w ^ n - z ^ n‖
        ≤ 1 * ‖w - z‖ := mul_le_mul (padicComplex_norm_nat_le_one p _)
            (norm_pow_sub_pow_le hw hz n) (norm_nonneg _) zero_le_one
      _ = ‖w - z‖ := one_mul _
  have htail_bound : ∀ w z : ℂ_[p], ‖w‖ ≤ 1 → ‖z‖ ≤ 1 →
      ‖f w - f z - dP z * (w - z)‖ ≤ max (‖w - z‖ ^ 2) ((p : ℝ)⁻¹ * ‖w - z‖) := by
    intro w z hw hz
    have hsw := hterm_summable w hw
    have hsz := hterm_summable z hz
    have hfw : f w = Peval w + ∑' k : ℕ, term w (k + p) := by
      simpa [f, Peval, term] using (hsw.sum_add_tsum_nat_add p).symm
    have hfz : f z = Peval z + ∑' k : ℕ, term z (k + p) := by
      simpa [f, Peval, term] using (hsz.sum_add_tsum_nat_add p).symm
    have hsw' : Summable (fun k => term w (k + p)) := (summable_nat_add_iff p).2 hsw
    have hsz' : Summable (fun k => term z (k + p)) := (summable_nat_add_iff p).2 hsz
    have hsplit : f w - f z - dP z * (w - z) =
        (Peval w - Peval z - dP z * (w - z)) +
          ∑' k : ℕ, (term w (k + p) - term z (k + p)) := by
      rw [hfw, hfz, hsw'.tsum_sub hsz']
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have hPeval : Peval w - Peval z - dP z * (w - z) =
          ∑ n ∈ Finset.range p, (n.factorial : ℂ_[p]) *
            (w ^ n - z ^ n - (n : ℂ_[p]) * z ^ (n - 1) * (w - z)) := by
        simp only [Peval, dP, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast
        ring
      rw [hPeval]
      refine (ultrametric_norm_sum_le (Finset.range p) _ (‖w - z‖ ^ 2) (sq_nonneg _) ?_).trans
        (le_max_left _ _)
      intro n _
      rw [norm_mul]
      calc ‖(n.factorial : ℂ_[p])‖ * ‖w ^ n - z ^ n - (n : ℂ_[p]) * z ^ (n - 1) * (w - z)‖
          ≤ 1 * ‖w - z‖ ^ 2 := mul_le_mul (padicComplex_norm_nat_le_one p _)
              (norm_pow_taylor_le p hw hz n) (norm_nonneg _) zero_le_one
        _ = ‖w - z‖ ^ 2 := one_mul _
    · refine (ultrametric_norm_tsum_le _ (hsw'.sub hsz') ((p : ℝ)⁻¹ * ‖w - z‖)
          (by positivity) ?_).trans (le_max_right _ _)
      intro k
      dsimp only [term]
      rw [← mul_sub, norm_mul]
      have hfac_le : ‖((k + p).factorial : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        have hdiv1 : 1 ≤ (k + p) / p := by
          rw [Nat.add_div_right _ hp_prime.pos]
          exact Nat.le_add_left 1 _
        exact (padicComplex_norm_factorial_le p (k + p)).trans
          (by simpa using pow_le_pow_of_le_one hq_nonneg hq_lt1.le hdiv1)
      exact mul_le_mul hfac_le (norm_pow_sub_pow_le hw hz (k + p)) (norm_nonneg _) hq_nonneg
  have hdP_lip : ∀ w z : ℂ_[p], ‖w‖ ≤ 1 → ‖z‖ ≤ 1 → ‖dP w - dP z‖ ≤ ‖w - z‖ := by
    intro w z hw hz
    have hdiff : dP w - dP z =
        ∑ n ∈ Finset.range p, ((n * n.factorial : ℕ) : ℂ_[p]) * (w ^ (n - 1) - z ^ (n - 1)) := by
      simp only [dP, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hdiff]
    refine ultrametric_norm_sum_le (Finset.range p) _ ‖w - z‖ (norm_nonneg _) (fun n _ => ?_)
    rw [norm_mul]
    calc ‖((n * n.factorial : ℕ) : ℂ_[p])‖ * ‖w ^ (n - 1) - z ^ (n - 1)‖
        ≤ 1 * ‖w - z‖ := mul_le_mul (padicComplex_norm_nat_le_one p _)
            (norm_pow_sub_pow_le hw hz (n - 1)) (norm_nonneg _) zero_le_one
      _ = ‖w - z‖ := one_mul _
  have hf_z₀ : ‖f z₀‖ ≤ (p : ℝ)⁻¹ := by
    have hsz₀ := hterm_summable z₀ hz₀_norm.le
    have hfz₀ : f z₀ = Peval z₀ + ∑' k : ℕ, term z₀ (k + p) := by
      simpa [f, Peval, term] using (hsz₀.sum_add_tsum_nat_add p).symm
    rw [hfz₀, hz₀_eval, zero_add]
    refine ultrametric_norm_tsum_le _ ((summable_nat_add_iff p).2 hsz₀) (p : ℝ)⁻¹ hq_nonneg ?_
    intro k
    dsimp only [term]
    rw [norm_mul, norm_pow, hz₀_norm, one_pow, mul_one]
    have hdiv1 : 1 ≤ (k + p) / p := by
      rw [Nat.add_div_right _ hp_prime.pos]
      exact Nat.le_add_left 1 _
    exact (padicComplex_norm_factorial_le p (k + p)).trans
      (by simpa using pow_le_pow_of_le_one hq_nonneg hq_lt1.le hdiv1)
  let seq : ℕ → ℂ_[p] := Nat.rec z₀ (fun _ x => x - f x / dP z₀)
  have hseq : ∀ k : ℕ, ‖seq k‖ ≤ 1 ∧ ‖seq k - z₀‖ ≤ (p : ℝ)⁻¹ ∧ ‖f (seq k)‖ ≤ (p : ℝ)⁻¹ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hz₀_norm.le, by simp [seq, hq_nonneg], by simpa [seq] using hf_z₀⟩
    | succ k ih =>
      rcases ih with ⟨hk_le1, hk_near, hk_f⟩
      have hstep_eq : seq (k + 1) - seq k = -(f (seq k) / dP z₀) := by
        dsimp only [seq]
        ring
      have hstep_norm : ‖seq (k + 1) - seq k‖ ≤ (p : ℝ)⁻¹ ^ (k + 1) := by
        rw [hstep_eq, norm_neg, norm_div, hdP_z₀, div_one]
        exact hk_f
      have hstep_q : ‖seq (k + 1) - seq k‖ ≤ (p : ℝ)⁻¹ :=
        hstep_norm.trans (by simpa using pow_le_pow_of_le_one hq_nonneg hq_lt1.le (Nat.succ_pos k))
      have hk1_le1 : ‖seq (k + 1)‖ ≤ 1 := by
        have hsp : seq (k + 1) = (seq (k + 1) - seq k) + seq k := by ring
        rw [hsp]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hstep_q.trans hq_lt1.le) hk_le1)
      have hk1_near : ‖seq (k + 1) - z₀‖ ≤ (p : ℝ)⁻¹ := by
        have hsp : seq (k + 1) - z₀ = (seq (k + 1) - seq k) + (seq k - z₀) := by ring
        rw [hsp]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hstep_q hk_near)
      have hf_cancel : f (seq k) + dP z₀ * (seq (k + 1) - seq k) = 0 := by
        rw [hstep_eq]
        field_simp [hdP_ne]
        ring
      have hf_split : f (seq (k + 1)) =
          (dP (seq k) - dP z₀) * (seq (k + 1) - seq k) +
            (f (seq (k + 1)) - f (seq k) - dP (seq k) * (seq (k + 1) - seq k)) := by
        linear_combination hf_cancel
      have hterm1 : ‖(dP (seq k) - dP z₀) * (seq (k + 1) - seq k)‖ ≤ (p : ℝ)⁻¹ ^ (k + 2) := by
        rw [norm_mul]
        calc ‖dP (seq k) - dP z₀‖ * ‖seq (k + 1) - seq k‖
            ≤ ‖seq k - z₀‖ * ‖seq (k + 1) - seq k‖ :=
              mul_le_mul_of_nonneg_right (hdP_lip (seq k) z₀ hk_le1 hz₀_norm.le) (norm_nonneg _)
          _ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (k + 1) :=
              mul_le_mul hk_near hstep_norm (norm_nonneg _) hq_nonneg
          _ = (p : ℝ)⁻¹ ^ (k + 2) := by rw [← pow_succ']
      have hterm2 : ‖f (seq (k + 1)) - f (seq k) - dP (seq k) * (seq (k + 1) - seq k)‖ ≤
          (p : ℝ)⁻¹ ^ (k + 2) := by
        refine (htail_bound (seq (k + 1)) (seq k) hk1_le1 hk_le1).trans (max_le ?_ ?_)
        · calc ‖seq (k + 1) - seq k‖ ^ 2
              ≤ ((p : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by gcongr
            _ = (p : ℝ)⁻¹ ^ ((k + 1) * 2) := by rw [← pow_mul]
            _ ≤ (p : ℝ)⁻¹ ^ (k + 2) :=
                pow_le_pow_of_le_one hq_nonneg hq_lt1.le (by omega)
        · calc (p : ℝ)⁻¹ * ‖seq (k + 1) - seq k‖
              ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (k + 1) := by gcongr
            _ = (p : ℝ)⁻¹ ^ (k + 2) := by rw [← pow_succ']
      have hk1_f : ‖f (seq (k + 1))‖ ≤ (p : ℝ)⁻¹ ^ (k + 2) := by
        rw [hf_split]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hterm1 hterm2)
      exact ⟨hk1_le1, hk1_near, hk1_f⟩
  have hseq_cauchy : CauchySeq seq := by
    refine cauchySeq_of_dist_le_of_summable (fun k => (p : ℝ)⁻¹ ^ (k + 1)) (fun k => ?_) ?_
    · rw [dist_comm, dist_eq_norm]
      have hstep : seq (k + 1) - seq k = -(f (seq k) / dP z₀) := by
        dsimp only [seq]
        ring
      rw [hstep, norm_neg, norm_div, hdP_z₀, div_one]
      exact (hseq k).2.2
    · exact (summable_geometric_of_lt_one hq_nonneg hq_lt1).comp_injective Nat.succ_injective
  obtain ⟨z_inf, hz_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hz_near : ‖z_inf - z₀‖ ≤ (p : ℝ)⁻¹ := by
    have hlim : Filter.Tendsto (fun k => ‖seq k - z₀‖) Filter.atTop (nhds ‖z_inf - z₀‖) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto z_inf).comp hz_lim
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k => (hseq k).2.1)
  have hz_norm : ‖z_inf‖ = 1 := by
    have hsp : z_inf = (z_inf - z₀) + z₀ := by ring
    have hne : ‖z_inf - z₀‖ ≠ ‖z₀‖ := by
      rw [hz₀_norm]
      exact (hz_near.trans_lt hq_lt1).ne
    rw [hsp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hz₀_norm]
    exact max_eq_right (hz_near.trans hq_lt1.le)
  have hf_z_inf : f z_inf = 0 := by
    rw [← norm_eq_zero]
    have hbound : ∀ k : ℕ, ‖f z_inf‖ ≤ ‖z_inf - seq k‖ + (p : ℝ)⁻¹ ^ (k + 1) := by
      intro k
      calc ‖f z_inf‖
          = ‖(f z_inf - f (seq k)) + f (seq k)‖ := by ring_nf
        _ ≤ ‖f z_inf - f (seq k)‖ + ‖f (seq k)‖ := norm_add_le _ _
        _ ≤ ‖z_inf - seq k‖ + (p : ℝ)⁻¹ ^ (k + 1) :=
            add_le_add (hf_sub_le z_inf (seq k) hz_norm.le (hseq k).1) (hseq k).2.2
    have h_zero_lim : Filter.Tendsto (fun k : ℕ => ‖z_inf - seq k‖ + (p : ℝ)⁻¹ ^ (k + 1))
        Filter.atTop (nhds (0 + 0)) := by
      refine Filter.Tendsto.add ?_ ?_
      · have : Filter.Tendsto (fun k => dist z_inf (seq k)) Filter.atTop (nhds (dist z_inf z_inf)) :=
          (continuous_const.dist continuous_id).tendsto z_inf |>.comp hz_lim
        simpa [dist_eq_norm] using this
      · exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).comp (Filter.tendsto_add_atTop_nat 1)
    rw [add_zero] at h_zero_lim
    exact le_antisymm (ge_of_tendsto h_zero_lim (Filter.Eventually.of_forall hbound)) (norm_nonneg _)
  refine ⟨z_inf, ?_, ?_⟩
  · rw [hz_norm, one_pow]
    exact hp_gt1
  · have hs := (hterm_summable z_inf hz_norm.le).hasSum.tendsto_sum_nat
    simpa [f, term, hf_z_inf] using hs
