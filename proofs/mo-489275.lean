import OMAStatements.S_mo_489275
import Mathlib

namespace OMA_Proof_489275

open MeasureTheory Set OMA.S_mo_489275

noncomputable def a (k : ℕ) : ℝ := (2 : ℝ) ^ (4 ^ k)
noncomputable def w (k : ℕ) : ℝ := 1 / (a k) ^ 3
noncomputable def eps (k : ℕ) : ℝ := 1 / (a k) ^ 7
noncomputable def I (k : ℕ) : Set ℝ := Ioo (a k) (a k + eps k)
noncomputable def mu (k : ℕ) : Measure ℝ := ENNReal.ofReal (1 / eps k) • volume.restrict (I k)

lemma four_pow_ge (k : ℕ) : k + 1 ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma a_succ (k : ℕ) : a (k + 1) = (a k) ^ 4 := by
  simp only [a, pow_succ, pow_mul]

lemma two_le_a (k : ℕ) : (2 : ℝ) ≤ a k := by
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ (4 ^ k) := pow_le_pow_right₀ (by norm_num) h1

lemma a_pos (k : ℕ) : 0 < a k := by linarith [two_le_a k]

lemma a_ge_two_pow (k : ℕ) : (2 : ℝ) ^ (k + 1) ≤ a k :=
  pow_le_pow_right₀ (by norm_num) (four_pow_ge k)

lemma a_mono : Monotone a := by
  intro j k hjk
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hjk)

lemma w_pos (k : ℕ) : 0 < w k := div_pos one_pos (pow_pos (a_pos k) 3)

lemma eps_pos (k : ℕ) : 0 < eps k := div_pos one_pos (pow_pos (a_pos k) 7)

lemma eps_le_one (k : ℕ) : eps k ≤ 1 := by
  dsimp only [eps]
  rw [div_le_one (pow_pos (a_pos k) 7)]
  have h := two_le_a k
  exact one_le_pow₀ (by linarith)

lemma a_add_eps_lt_succ (k : ℕ) : a k + eps k < a (k + 1) := by
  rw [a_succ]
  have h2 := two_le_a k
  have he := eps_le_one k
  nlinarith [sq_nonneg (a k - 2), sq_nonneg ((a k) ^ 2 - 4)]

lemma a_ge_mul_two_pow (n j : ℕ) : a n * (2 : ℝ) ^ j ≤ a (n + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, a_succ, pow_succ]
    have h2 : (2 : ℝ) ≤ a (n + j) := two_le_a (n + j)
    have h4 : 2 * a (n + j) ≤ (a (n + j)) ^ 4 := by
      nlinarith [sq_nonneg (a (n + j) - 2)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]

lemma summable_w : Summable w := by
  refine Summable.of_nonneg_of_le (fun k => (w_pos k).le) (fun k => ?_)
    (summable_geometric_two)
  dsimp only [w]
  have h1 : (2 : ℝ) ^ k ≤ (a k) ^ 3 := by
    have h2 : (2 : ℝ) ^ k ≤ a k := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        _ ≤ a k := a_ge_two_pow k
    have h3 : a k ≤ (a k) ^ 3 := by
      have h2' := two_le_a k
      nlinarith [sq_nonneg (a k)]
    linarith
  calc 1 / (a k) ^ 3 ≤ 1 / (2 : ℝ) ^ k := one_div_le_one_div_of_le (pow_pos (by norm_num) k) h1
    _ = ((1 : ℝ) / 2) ^ k := by rw [one_div_pow]

noncomputable def Z : ℝ := ∑' k, w k

lemma Z_pos : 0 < Z := by
  calc (0 : ℝ) < w 0 := w_pos 0
    _ ≤ ∑' k, w k := summable_w.le_tsum 0 (fun k _ => (w_pos k).le)

noncomputable def p (k : ℕ) : ℝ := w k / Z

lemma p_pos (k : ℕ) : 0 < p k := div_pos (w_pos k) Z_pos

lemma summable_p : Summable p := summable_w.div_const Z

lemma tsum_p : ∑' k, p k = 1 := by
  simp only [p, tsum_div_const]
  exact div_self Z_pos.ne'

lemma mu_univ (k : ℕ) : mu k univ = 1 := by
  simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, I, Real.volume_Ioo]
  have he : 0 < eps k := eps_pos k
  rw [add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel he.ne',
    ENNReal.ofReal_one]

instance mu_prob (k : ℕ) : IsProbabilityMeasure (mu k) := ⟨mu_univ k⟩

lemma mu_singleton (k : ℕ) (x : ℝ) : mu k {x} = 0 := by
  simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
  rw [measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

lemma mu_Ici_of_le {k : ℕ} {t : ℝ} (ht : t ≤ a k) : mu k (Ici t) = 1 := by
  have hsub : I k ⊆ Ici t := fun x hx => le_trans ht hx.1.le
  rw [← mu_univ k]
  simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ici,
    Measure.restrict_apply_univ, Set.inter_eq_right.mpr hsub]

lemma mu_Ici_of_ge {k : ℕ} {t : ℝ} (ht : a k + eps k ≤ t) : mu k (Ici t) = 0 := by
  have hdisj : Ici t ∩ I k = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ici, I, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2 h3; linarith
  simp [mu, Measure.restrict_apply measurableSet_Ici, hdisj]

lemma mu_ae_mem_I (k : ℕ) : ∀ᵐ x ∂(mu k), x ∈ I k := by
  rw [ae_iff]
  simp only [mu, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (1 / eps k) * (volume.restrict (I k)) (I k)ᶜ = 0
  have hmeas : MeasurableSet (I k) := measurableSet_Ioo
  rw [Measure.restrict_apply hmeas.compl, Set.compl_inter_self, measure_empty, mul_zero]

lemma mu_integrable_id (k : ℕ) : Integrable (fun x : ℝ => x) (mu k) := by
  refine Integrable.of_bound continuous_id.aestronglyMeasurable (a k + eps k) ?_
  filter_upwards [mu_ae_mem_I k] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (lt_trans (a_pos k) hx.1)]
  exact hx.2.le

lemma mu_integrable_sq (k : ℕ) : Integrable (fun x : ℝ => |x| ^ (1 + (1 : ℝ))) (mu k) := by
  have hcont : Continuous (fun x : ℝ => |x| ^ (1 + (1 : ℝ))) := by
    have : (fun x : ℝ => |x| ^ (1 + (1 : ℝ))) = fun x : ℝ => x ^ 2 := by
      ext x
      norm_num [Real.rpow_two]
    rw [this]
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable ((a k + eps k) ^ 2) ?_
  filter_upwards [mu_ae_mem_I k] with x hx
  have hx0 : 0 < x := lt_trans (a_pos k) hx.1
  have hpow : |x| ^ (1 + (1 : ℝ)) = x ^ 2 := by norm_num [Real.rpow_two]
  rw [hpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  nlinarith [hx.2]

lemma mu_integral_bounds (k : ℕ) : a k ≤ ∫ x, x ∂(mu k) ∧ ∫ x, x ∂(mu k) ≤ a k + eps k := by
  constructor
  · calc a k = ∫ _, a k ∂(mu k) := by simp [probReal_univ]
      _ ≤ ∫ x, x ∂(mu k) := by
          refine integral_mono_ae (integrable_const _) (mu_integrable_id k) ?_
          filter_upwards [mu_ae_mem_I k] with x hx
          exact hx.1.le
  · calc ∫ x, x ∂(mu k) ≤ ∫ _, (a k + eps k) ∂(mu k) := by
          refine integral_mono_ae (mu_integrable_id k) (integrable_const _) ?_
          filter_upwards [mu_ae_mem_I k] with x hx
          exact hx.2.le
      _ = a k + eps k := by simp [probReal_univ]

noncomputable def m (k : ℕ) : Measure ℝ := ENNReal.ofReal (p k) • mu k
noncomputable def P : Measure ℝ := Measure.sum m

lemma P_univ : P univ = 1 := by
  rw [P, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k, m k univ = ENNReal.ofReal (p k) := by
    intro k
    simp [m, mu_univ k]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (p_pos k).le) summable_p, tsum_p, ENNReal.ofReal_one]

instance P_prob : IsProbabilityMeasure P := ⟨P_univ⟩

instance P_null_singleton : NullSingletonClass P := by
  refine ⟨fun x => ?_⟩
  rw [P, Measure.sum_apply _ (measurableSet_singleton x)]
  simp [m, mu_singleton]

lemma P_ae_pos : ∀ᵐ x ∂P, 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [hset, P, Measure.sum_apply _ measurableSet_Iic]
  have hterm : ∀ k, m k (Iic 0) = 0 := by
    intro k
    have hdisj : Iic 0 ∩ I k = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, I, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 h3; linarith [a_pos k]
    simp [m, mu, Measure.restrict_apply measurableSet_Iic, hdisj]
  simp [hterm]

lemma P_Ioi_pos (b : ℝ) : 0 < P (Ioi b) := by
  obtain ⟨k, hk⟩ := exists_nat_gt b
  have hba : b < a k := by
    have hk2 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have : k < 2 ^ (k + 1) := by
        calc k < 2 ^ k := Nat.lt_two_pow_self
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      exact_mod_cast this
    linarith [a_ge_two_pow k]
  have hsub : I k ⊆ Ioi b := fun x hx => lt_trans hba hx.1
  have hmk : m k (Ioi b) = ENNReal.ofReal (p k) := by
    have h1 : mu k (Ioi b) = 1 := by
      rw [← mu_univ k]
      simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi,
        Measure.restrict_apply_univ, Set.inter_eq_right.mpr hsub]
    simp [m, h1]
  rw [P, Measure.sum_apply _ measurableSet_Ioi]
  calc (0 : ENNReal) < ENNReal.ofReal (p k) := ENNReal.ofReal_pos.mpr (p_pos k)
    _ = m k (Ioi b) := hmk.symm
    _ ≤ ∑' j, m j (Ioi b) := ENNReal.le_tsum k

lemma P_integrable_id : Integrable (fun x : ℝ => x) P := by
  refine integrable_sum_measure (fun k => (mu_integrable_id k).smul_measure ENNReal.ofReal_ne_top) ?_
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_)
    (summable_geometric_two.mul_left (2 / Z))
  rw [m, integral_smul_measure, ENNReal.toReal_ofReal (p_pos k).le, smul_eq_mul]
  have hle : ∫ x, ‖x‖ ∂(mu k) ≤ 2 * a k := by
    calc ∫ x, ‖x‖ ∂(mu k) ≤ ∫ _, (2 * a k) ∂(mu k) := by
          refine integral_mono_ae (mu_integrable_id k).norm (integrable_const _) ?_
          filter_upwards [mu_ae_mem_I k] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (lt_trans (a_pos k) hx.1)]
          linarith [hx.2, eps_le_one k, two_le_a k]
      _ = 2 * a k := by simp [probReal_univ]
  have hpa : p k * (2 * a k) ≤ (2 / Z) * ((1 : ℝ) / 2) ^ k := by
    dsimp only [p, w]
    have hpow : (2 : ℝ) ^ k ≤ (a k) ^ 2 := by
      have h1 : (2 : ℝ) ^ k ≤ a k := by
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
          _ ≤ a k := a_ge_two_pow k
      nlinarith [two_le_a k]
    have hinv : 1 / (a k) ^ 2 ≤ ((1 : ℝ) / 2) ^ k := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (pow_pos (by norm_num) k) hpow
    have hZ0 : 0 < Z := Z_pos
    have ha0 : 0 < a k := a_pos k
    have heq : 1 / (a k) ^ 3 / Z * (2 * a k) = (2 / Z) * (1 / (a k) ^ 2) := by
      field_simp [hZ0.ne', ha0.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  calc p k * ∫ x, ‖x‖ ∂(mu k) ≤ p k * (2 * a k) := mul_le_mul_of_nonneg_left hle (p_pos k).le
    _ ≤ (2 / Z) * ((1 : ℝ) / 2) ^ k := hpa

lemma P_integrable_sq : Integrable (fun x : ℝ => |x| ^ (1 + (1 : ℝ))) P := by
  refine integrable_sum_measure (fun k => (mu_integrable_sq k).smul_measure ENNReal.ofReal_ne_top) ?_
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_)
    (summable_geometric_two.mul_left (4 / Z))
  rw [m, integral_smul_measure, ENNReal.toReal_ofReal (p_pos k).le, smul_eq_mul]
  have hle : ∫ x, ‖|x| ^ (1 + (1 : ℝ))‖ ∂(mu k) ≤ 4 * (a k) ^ 2 := by
    calc ∫ x, ‖|x| ^ (1 + (1 : ℝ))‖ ∂(mu k) ≤ ∫ _, (4 * (a k) ^ 2) ∂(mu k) := by
          refine integral_mono_ae (mu_integrable_sq k).norm (integrable_const _) ?_
          filter_upwards [mu_ae_mem_I k] with x hx
          have hpow : |x| ^ (1 + (1 : ℝ)) = x ^ 2 := by norm_num [Real.rpow_two]
          rw [hpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
          have hx_le : x ≤ 2 * a k := by linarith [hx.2, eps_le_one k, two_le_a k]
          have hx0 : 0 < x := lt_trans (a_pos k) hx.1
          nlinarith
      _ = 4 * (a k) ^ 2 := by simp [probReal_univ]
  have hpa : p k * (4 * (a k) ^ 2) ≤ (4 / Z) * ((1 : ℝ) / 2) ^ k := by
    dsimp only [p, w]
    have hpow : (2 : ℝ) ^ k ≤ a k := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        _ ≤ a k := a_ge_two_pow k
    have hinv : 1 / a k ≤ ((1 : ℝ) / 2) ^ k := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (pow_pos (by norm_num) k) hpow
    have hZ0 : 0 < Z := Z_pos
    have ha0 : 0 < a k := a_pos k
    have heq : 1 / (a k) ^ 3 / Z * (4 * (a k) ^ 2) = (4 / Z) * (1 / a k) := by
      field_simp [hZ0.ne', ha0.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  calc p k * ∫ x, ‖|x| ^ (1 + (1 : ℝ))‖ ∂(mu k) ≤ p k * (4 * (a k) ^ 2) :=
        mul_le_mul_of_nonneg_left hle (p_pos k).le
    _ ≤ (4 / Z) * ((1 : ℝ) / 2) ^ k := hpa

noncomputable def tailMass (n : ℕ) : ℝ := ∑' k : ℕ, w (n + k)
noncomputable def tailNum (n : ℕ) : ℝ := ∑' k : ℕ, w (n + k) * ∫ x, x ∂(mu (n + k))

lemma summable_w_shift (n : ℕ) : Summable (fun k => w (n + k)) := by
  simp_rw [Nat.add_comm n]
  exact (summable_nat_add_iff n).mpr summable_w

lemma summable_num : Summable (fun k => w k * ∫ x, x ∂(mu k)) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (w_pos k).le (le_trans (a_pos k).le (mu_integral_bounds k).1))
    (fun k => ?_) (summable_geometric_two.mul_left 2)
  have h1 : ∫ x, x ∂(mu k) ≤ 2 * a k := by
    linarith [(mu_integral_bounds k).2, eps_le_one k, two_le_a k]
  have h2 : w k * (2 * a k) = 2 * (1 / (a k) ^ 2) := by
    dsimp only [w]
    have ha0 := (a_pos k).ne'
    field_simp [ha0]
  have hpow : (2 : ℝ) ^ k ≤ (a k) ^ 2 := by
    have h3 : (2 : ℝ) ^ k ≤ a k := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        _ ≤ a k := a_ge_two_pow k
    nlinarith [two_le_a k]
  have hinv : 1 / (a k) ^ 2 ≤ ((1 : ℝ) / 2) ^ k := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (pow_pos (by norm_num) k) hpow
  calc w k * ∫ x, x ∂(mu k) ≤ w k * (2 * a k) := mul_le_mul_of_nonneg_left h1 (w_pos k).le
    _ = 2 * (1 / (a k) ^ 2) := h2
    _ ≤ 2 * ((1 : ℝ) / 2) ^ k := mul_le_mul_of_nonneg_left hinv (by norm_num)

lemma summable_num_shift (n : ℕ) : Summable (fun k => w (n + k) * ∫ x, x ∂(mu (n + k))) := by
  simp_rw [Nat.add_comm n]
  exact (summable_nat_add_iff n).mpr summable_num

lemma tailMass_pos (n : ℕ) : 0 < tailMass n := by
  calc (0 : ℝ) < w (n + 0) := w_pos (n + 0)
    _ ≤ ∑' k, w (n + k) := (summable_w_shift n).le_tsum 0 (fun k _ => (w_pos _).le)

lemma tailRatio_bounds (n : ℕ) :
    a n + eps n < tailNum n / tailMass n ∧ tailNum n / tailMass n < a (n + 1) := by
  have hM : 0 < tailMass n := tailMass_pos n
  constructor
  · rw [lt_div_iff₀ hM]
    have hdiff_sum : Summable (fun k => w (n + k) * (∫ x, x ∂(mu (n + k)) - (a n + eps n))) := by
      have h1 := summable_num_shift n
      have h2 := (summable_w_shift n).mul_right (a n + eps n)
      have heq : (fun k => w (n + k) * (∫ x, x ∂(mu (n + k)) - (a n + eps n))) =
          (fun k => w (n + k) * ∫ x, x ∂(mu (n + k)) - w (n + k) * (a n + eps n)) := by
        ext k; ring
      rw [heq]
      exact h1.sub h2
    have hdiff_eq : tailNum n - (a n + eps n) * tailMass n =
        ∑' k, w (n + k) * (∫ x, x ∂(mu (n + k)) - (a n + eps n)) := by
      rw [tailNum, tailMass, ← tsum_mul_left, ← (summable_num_shift n).tsum_sub ((summable_w_shift n).mul_left (a n + eps n))]
      congr 1; ext k; ring
    suffices hpos : 0 < ∑' k, w (n + k) * (∫ x, x ∂(mu (n + k)) - (a n + eps n)) by linarith
    have hsplit1 := hdiff_sum.tsum_eq_zero_add
    have hdiff_sum1 : Summable (fun k => w (n + (k + 1)) * (∫ x, x ∂(mu (n + (k + 1))) - (a n + eps n))) :=
      (summable_nat_add_iff 1).mpr hdiff_sum
    have hsplit2 := hdiff_sum1.tsum_eq_zero_add
    rw [hsplit1, hsplit2]
    have htail_nonneg : 0 ≤ ∑' k, w (n + (k + 1 + 1)) * (∫ x, x ∂(mu (n + (k + 1 + 1))) - (a n + eps n)) := by
      refine tsum_nonneg (fun k => mul_nonneg (w_pos _).le ?_)
      have h1 : a n + eps n < a (n + 1) := a_add_eps_lt_succ n
      have h2 : a (n + 1) ≤ a (n + (k + 1 + 1)) := a_mono (by omega)
      linarith [(mu_integral_bounds (n + (k + 1 + 1))).1]
    have hterm0 : -(1 / (a n) ^ 10) ≤ w (n + 0) * (∫ x, x ∂(mu (n + 0)) - (a n + eps n)) := by
      simp only [Nat.add_zero]
      have h1 := (mu_integral_bounds n).1
      have h2 : -(w n * eps n) = -(1 / (a n) ^ 10) := by
        dsimp only [w, eps]; ring
      nlinarith [w_pos n]
    have hterm1 : (1 / 2 : ℝ) / (a n) ^ 8 ≤ w (n + 1) * (∫ x, x ∂(mu (n + 1)) - (a n + eps n)) := by
      have h1 := (mu_integral_bounds (n + 1)).1
      have ha2 : (2 : ℝ) ≤ a n := two_le_a n
      have he1 : eps n ≤ 1 := eps_le_one n
      have hsub : (1 / 2 : ℝ) * a (n + 1) ≤ a (n + 1) - (a n + eps n) := by
        rw [a_succ]
        nlinarith [sq_nonneg (a n - 2), sq_nonneg ((a n) ^ 2 - 4)]
      have heq : w (n + 1) * ((1 / 2 : ℝ) * a (n + 1)) = (1 / 2 : ℝ) / (a n) ^ 8 := by
        dsimp only [w]
        rw [a_succ]
        have ha0 := (a_pos n).ne'
        field_simp [ha0]
      have hle : w (n + 1) * ((1 / 2 : ℝ) * a (n + 1)) ≤ w (n + 1) * (∫ x, x ∂(mu (n + 1)) - (a n + eps n)) :=
        mul_le_mul_of_nonneg_left (by linarith) (w_pos (n + 1)).le
      linarith
    have hstrict : (1 : ℝ) / (a n) ^ 10 < (1 / 2 : ℝ) / (a n) ^ 8 := by
      have ha0 : 0 < a n := a_pos n
      have ha2 : 2 ≤ a n := two_le_a n
      have hp8 : 0 < (a n) ^ 8 := pow_pos ha0 8
      have hp10 : 0 < (a n) ^ 10 := pow_pos ha0 10
      rw [div_lt_div_iff₀ hp10 hp8]
      have hpow : (a n) ^ 10 = (a n) ^ 8 * (a n) ^ 2 := by ring
      have hsq4 : (4 : ℝ) ≤ (a n) ^ 2 := by nlinarith
      rw [hpow]
      nlinarith
    linarith
  · rw [div_lt_iff₀ hM]
    have hsplit := (summable_num_shift n).tsum_eq_zero_add
    rw [tailNum, hsplit]
    have hterm0 : w (n + 0) * ∫ x, x ∂(mu (n + 0)) ≤ w n * (a n + 1) := by
      simp only [Nat.add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith [(mu_integral_bounds n).2, eps_le_one n]) (w_pos n).le
    have htail : ∑' k, w (n + (k + 1)) * ∫ x, x ∂(mu (n + (k + 1))) ≤ 4 * w n := by
      have hsum_dom : Summable (fun k : ℕ => (2 / (a (n + 1)) ^ 2) * ((1 : ℝ) / 2) ^ k) :=
        summable_geometric_two.mul_left _
      have hle_sum : ∑' k, w (n + (k + 1)) * ∫ x, x ∂(mu (n + (k + 1))) ≤
          ∑' k : ℕ, (2 / (a (n + 1)) ^ 2) * ((1 : ℝ) / 2) ^ k := by
        refine ((summable_nat_add_iff 1).mpr (summable_num_shift n)).tsum_le_tsum (fun k => ?_) hsum_dom
        have h1 : ∫ x, x ∂(mu (n + (k + 1))) ≤ 2 * a (n + (k + 1)) := by
          linarith [(mu_integral_bounds (n + (k + 1))).2, eps_le_one (n + (k + 1)), two_le_a (n + (k + 1))]
        have h2 : w (n + (k + 1)) * (2 * a (n + (k + 1))) = 2 / (a (n + (k + 1))) ^ 2 := by
          dsimp only [w]
          have ha0 := (a_pos (n + (k + 1))).ne'
          field_simp [ha0]
        have h3 : a (n + 1) * (2 : ℝ) ^ k ≤ a (n + (k + 1)) := by
          have : n + (k + 1) = (n + 1) + k := by omega
          rw [this]
          exact a_ge_mul_two_pow (n + 1) k
        have h4 : (a (n + 1)) ^ 2 * (2 : ℝ) ^ k ≤ (a (n + (k + 1))) ^ 2 := by
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have ha1 : 0 < a (n + 1) := a_pos (n + 1)
          have ha2' : 0 < a (n + (k + 1)) := a_pos (n + (k + 1))
          have hsq : (a (n + 1) * (2 : ℝ) ^ k) ^ 2 ≤ (a (n + (k + 1))) ^ 2 := by
            have hprod_nonneg : 0 ≤ a (n + 1) * (2 : ℝ) ^ k := by positivity
            nlinarith
          have hsq2 : (a (n + 1)) ^ 2 * (2 : ℝ) ^ k ≤ (a (n + 1) * (2 : ℝ) ^ k) ^ 2 := by
            rw [mul_pow]
            have : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (a (n + 1))]
          linarith
        have h5 : 2 / (a (n + (k + 1))) ^ 2 ≤ (2 / (a (n + 1)) ^ 2) * ((1 : ℝ) / 2) ^ k := by
          rw [one_div_pow]
          have hd : 0 < (a (n + 1)) ^ 2 * (2 : ℝ) ^ k :=
            mul_pos (pow_pos (a_pos (n + 1)) 2) (pow_pos (by norm_num) k)
          have heq : (2 / (a (n + 1)) ^ 2) * (1 / (2 : ℝ) ^ k) = 2 / ((a (n + 1)) ^ 2 * (2 : ℝ) ^ k) := by
            field_simp [hd.ne']
          rw [heq]
          exact div_le_div_of_nonneg_left (by norm_num) hd h4
        calc w (n + (k + 1)) * ∫ x, x ∂(mu (n + (k + 1)))
          _ ≤ w (n + (k + 1)) * (2 * a (n + (k + 1))) := mul_le_mul_of_nonneg_left h1 (w_pos _).le
          _ = 2 / (a (n + (k + 1))) ^ 2 := h2
          _ ≤ (2 / (a (n + 1)) ^ 2) * ((1 : ℝ) / 2) ^ k := h5
      rw [tsum_mul_left, tsum_geometric_two] at hle_sum
      have h4 : 2 / (a (n + 1)) ^ 2 * 2 ≤ 4 * w n := by
        dsimp only [w]
        rw [a_succ]
        have ha2 : (2 : ℝ) ≤ a n := two_le_a n
        have hp3 : 0 < (a n) ^ 3 := pow_pos (a_pos n) 3
        have hle8 : (a n) ^ 3 ≤ ((a n) ^ 4) ^ 2 := by
          have : ((a n) ^ 4) ^ 2 = (a n) ^ 3 * (a n) ^ 5 := by ring
          rw [this]
          have : (1 : ℝ) ≤ (a n) ^ 5 := one_le_pow₀ (by linarith)
          nlinarith
        have hdiv : 1 / ((a n) ^ 4) ^ 2 ≤ 1 / (a n) ^ 3 := one_div_le_one_div_of_le hp3 hle8
        have heq4 : 2 / ((a n) ^ 4) ^ 2 * 2 = 4 * (1 / ((a n) ^ 4) ^ 2) := by ring
        linarith
      linarith
    have hMge : w n ≤ tailMass n := by
      rw [tailMass]
      simpa using (summable_w_shift n).le_tsum 0 (fun k _ => (w_pos _).le)
    have hlt : w n * (a n + 5) < a (n + 1) * w n := by
      rw [a_succ]
      have ha2 : 2 ≤ a n := two_le_a n
      have h5 : a n + 5 < (a n) ^ 4 := by
        nlinarith [sq_nonneg (a n - 2), sq_nonneg ((a n) ^ 2 - 4)]
      nlinarith [w_pos n]
    have hle_rhs : a (n + 1) * w n ≤ a (n + 1) * tailMass n :=
      mul_le_mul_of_nonneg_left hMge (a_pos (n + 1)).le
    linarith

lemma tailMean_eq_and_bounds (n : ℕ) :
    tailMean P n = tailNum n / tailMass n ∧
      a n + eps n < tailMean P n ∧ tailMean P n < a (n + 1) := by
  induction n with
  | zero =>
    have h0 : tailMean P 0 = tailNum 0 / tailMass 0 := by
      dsimp only [tailMean, tailNum, tailMass]
      rw [P, integral_sum_measure P_integrable_id]
      have hterm : ∀ k, ∫ x, x ∂(m k) = (w k * ∫ x, x ∂(mu k)) / Z := by
        intro k
        rw [m, integral_smul_measure, ENNReal.toReal_ofReal (p_pos k).le, smul_eq_mul, p]
        ring
      simp_rw [hterm, tsum_div_const, Nat.zero_add]
      rfl
    rw [h0]
    exact ⟨rfl, tailRatio_bounds 0⟩
  | succ n ih =>
    obtain ⟨_, hgt, hlt⟩ := ih
    set t := tailMean P n
    have hP_Ici : (P (Ici t)).toReal = tailMass (n + 1) / Z := by
      rw [P, Measure.sum_apply _ measurableSet_Ici]
      have hterm : ∀ k, m k (Ici t) = if n + 1 ≤ k then ENNReal.ofReal (p k) else 0 := by
        intro k
        split_ifs with hk
        · have htk : t ≤ a k := le_trans hlt.le (a_mono hk)
          simp [m, mu_Ici_of_le htk]
        · push Not at hk
          have hkt : a k + eps k ≤ t := by
            by_cases hkn : k = n
            · subst hkn; exact hgt.le
            · have hklt : k + 1 ≤ n := by omega
              calc a k + eps k ≤ a (k + 1) := (a_add_eps_lt_succ k).le
                _ ≤ a n := a_mono hklt
                _ ≤ a n + eps n := by linarith [eps_pos n]
                _ ≤ t := hgt.le
          simp [m, mu_Ici_of_ge hkt]
      simp_rw [hterm]
      have hsum_p_shift : Summable (fun j : ℕ => p (n + 1 + j)) := by
        simp_rw [Nat.add_comm (n + 1)]
        exact (summable_nat_add_iff (n + 1)).mpr summable_p
      have hsum_ite : (∑' k : ℕ, if n + 1 ≤ k then ENNReal.ofReal (p k) else 0) =
          ∑' j : ℕ, ENNReal.ofReal (p (n + 1 + j)) := by
        have h1 : ∀ k : ℕ, (if n + 1 ≤ k then ENNReal.ofReal (p k) else 0) =
            ENNReal.ofReal (if n + 1 ≤ k then p k else 0) := by
          intro k; split_ifs <;> simp
        simp_rw [h1]
        have hs1 : Summable (fun k : ℕ => if n + 1 ≤ k then p k else 0) := by
          refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [p_pos k])
            (fun k => by split_ifs <;> linarith [p_pos k]) summable_p
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by split_ifs <;> linarith [p_pos k]) hs1]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (p_pos _).le) hsum_p_shift]
        congr 1
        have hsplit2 := hs1.sum_add_tsum_nat_add (n + 1)
        have hfin : ∑ k ∈ Finset.range (n + 1), (if n + 1 ≤ k then p k else 0) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          simp [show ¬ n + 1 ≤ k by omega]
        have htail : (∑' j, if n + 1 ≤ j + (n + 1) then p (j + (n + 1)) else 0) =
            ∑' j, p (n + 1 + j) := by
          congr 1; ext j
          simp [Nat.add_comm]
        linarith
      rw [hsum_ite, ← ENNReal.ofReal_tsum_of_nonneg (fun j => (p_pos _).le) hsum_p_shift,
        ENNReal.toReal_ofReal (tsum_nonneg fun j => (p_pos _).le)]
      simp only [p, tailMass, tsum_div_const]
    have hint_Ici : ∫ x in Ici t, x ∂P = tailNum (n + 1) / Z := by
      rw [P, Measure.restrict_sum _ measurableSet_Ici]
      have hint_res : Integrable (fun x : ℝ => x) (Measure.sum fun k => (m k).restrict (Ici t)) := by
        rw [← Measure.restrict_sum _ measurableSet_Ici]
        exact P_integrable_id.restrict
      rw [integral_sum_measure hint_res]
      have hterm : ∀ k, ∫ x, x ∂((m k).restrict (Ici t)) =
          if n + 1 ≤ k then (w k * ∫ x, x ∂(mu k)) / Z else 0 := by
        intro k
        split_ifs with hk
        · have htk : t ≤ a k := le_trans hlt.le (a_mono hk)
          have hsub : I k ⊆ Ici t := fun x hx => le_trans htk hx.1.le
          have hres : (mu k).restrict (Ici t) = mu k := by
            simp only [mu, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ici,
              Set.inter_eq_right.mpr hsub]
          rw [m, Measure.restrict_smul, hres, integral_smul_measure,
            ENNReal.toReal_ofReal (p_pos k).le, smul_eq_mul, p]
          ring
        · push Not at hk
          have hkt : a k + eps k ≤ t := by
            by_cases hkn : k = n
            · subst hkn; exact hgt.le
            · have hklt : k + 1 ≤ n := by omega
              calc a k + eps k ≤ a (k + 1) := (a_add_eps_lt_succ k).le
                _ ≤ a n := a_mono hklt
                _ ≤ a n + eps n := by linarith [eps_pos n]
                _ ≤ t := hgt.le
          have hzero : (m k) (Ici t) = 0 := by simp [m, mu_Ici_of_ge hkt]
          have hres0 : (m k).restrict (Ici t) = 0 := Measure.restrict_eq_zero.mpr hzero
          rw [hres0, integral_zero_measure]
      simp_rw [hterm]
      have hs1 : Summable (fun k : ℕ => if n + 1 ≤ k then (w k * ∫ x, x ∂(mu k)) / Z else 0) := by
        refine Summable.of_nonneg_of_le
          (fun k => by
            split_ifs
            · exact div_nonneg (mul_nonneg (w_pos k).le (le_trans (a_pos k).le (mu_integral_bounds k).1)) Z_pos.le
            · exact le_rfl)
          (fun k => by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (mul_nonneg (w_pos k).le (le_trans (a_pos k).le (mu_integral_bounds k).1)) Z_pos.le)
          (summable_num.div_const Z)
      have hsplit := hs1.sum_add_tsum_nat_add (n + 1)
      have hfin : ∑ k ∈ Finset.range (n + 1), (if n + 1 ≤ k then (w k * ∫ x, x ∂(mu k)) / Z else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        simp [show ¬ n + 1 ≤ k by omega]
      have htail : (∑' j, if n + 1 ≤ j + (n + 1) then (w (j + (n + 1)) * ∫ x, x ∂(mu (j + (n + 1)))) / Z else 0) =
          tailNum (n + 1) / Z := by
        rw [tailNum, ← tsum_div_const]
        congr 1; ext j
        simp [Nat.add_comm]
      linarith
    have hstep : tailMean P (n + 1) = tailNum (n + 1) / tailMass (n + 1) := by
      change (∫ x in Ici t, x ∂P) / (P (Ici t)).toReal = tailNum (n + 1) / tailMass (n + 1)
      rw [hint_Ici, hP_Ici]
      exact div_div_div_cancel_right₀ Z_pos.ne' _ _
    rw [hstep]
    exact ⟨rfl, tailRatio_bounds (n + 1)⟩

lemma four_pow_ge_sq (n : ℕ) : n ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | n
    · norm_num
    · have h2 : (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
        zify; have : (0 : ℤ) ≤ n := Nat.cast_nonneg n; nlinarith
      calc (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := h2
        _ ≤ 4 * 4 ^ (n + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (n + 2) := by ring

theorem w_disproof : ¬ (∀ (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P],
    (∀ᵐ x ∂P, 0 < x) →
    (∀ b : ℝ, 0 < P (Ioi b)) →
    Integrable (fun x : ℝ => x) P →
    (∃ δ : ℝ, 0 < δ ∧ Integrable (fun x : ℝ => |x| ^ (1 + δ)) P) →
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → Real.log (tailMean P n) ≤ C * n) := by
  intro H
  obtain ⟨C, hC⟩ := H P P_ae_pos P_Ioi_pos P_integrable_id ⟨1, by norm_num, P_integrable_sq⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set n : ℕ := ⌈max C 0 / Real.log 2⌉₊ + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_gt : C / Real.log 2 < (n : ℝ) := by
    have h1 : max C 0 / Real.log 2 ≤ (⌈max C 0 / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : C / Real.log 2 ≤ max C 0 / Real.log 2 :=
      div_le_div_of_nonneg_right (le_max_left C 0) hlog2.le
    push_cast [n]
    linarith
  have hCn : C < (n : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hn_gt
  have hbound := hC n hn_pos
  have htm : a n < tailMean P n := by
    linarith [(tailMean_eq_and_bounds n).2.1, eps_pos n]
  have hlog_lt : Real.log (a n) < Real.log (tailMean P n) :=
    Real.log_lt_log (a_pos n) htm
  have hlog_an : Real.log (a n) = ((4 ^ n : ℕ) : ℝ) * Real.log 2 := by
    simp [a, Real.log_pow]
  have hsq : ((n : ℝ) ^ 2) ≤ ((4 ^ n : ℕ) : ℝ) := by
    exact_mod_cast four_pow_ge_sq n
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1 : C * (n : ℝ) < (n : ℝ) ^ 2 * Real.log 2 := by nlinarith
  have h2 : (n : ℝ) ^ 2 * Real.log 2 ≤ ((4 ^ n : ℕ) : ℝ) * Real.log 2 := by nlinarith
  linarith

end OMA_Proof_489275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489275.main) := OMA_Proof_489275.w_disproof

