import OMAReductions.R_mo_190458_R1
import Mathlib

namespace Mo190458H3

open OMA.S_mo_190458 Filter Finset
open scoped Topology

private lemma prob_pos (j : ℕ) : 0 < prob j := by
  unfold prob; positivity

private lemma prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  calc (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j * (1 / 2) := by rw [pow_succ]
    _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 2 := one_mul _

private lemma binMass_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binMass n p k := by
  unfold binMass
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma binMass_le_one (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    binMass n p k ≤ 1 := by
  by_cases hkn : k ≤ n
  · have hsum : ∑ j ∈ Finset.range (n + 1), binMass n p j = 1 := by
      have h := add_pow p (1 - p) n
      rw [add_sub_cancel, one_pow] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro j _
      unfold binMass; ring
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => binMass_nonneg n p hp0 hp1 j)
      (Finset.mem_range.mpr (by omega))
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    norm_num

private lemma cylinder_nonneg (n : ℕ) (k : ℕ → ℕ) (d : ℕ) : 0 ≤ cylinder n prob k d :=
  Finset.prod_nonneg (fun j _ =>
    binMass_nonneg n (prob j) (prob_pos j).le ((prob_le_half j).trans (by norm_num)) (k j))

private lemma cylinder_antitone (n : ℕ) (k : ℕ → ℕ) : Antitone (cylinder n prob k) := by
  apply antitone_nat_of_succ_le
  intro d
  unfold cylinder
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (cylinder_nonneg n k d)
    (binMass_le_one n (prob d) (prob_pos d).le ((prob_le_half d).trans (by norm_num)) (k d))

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)

private lemma sum_prob_Ico_le (L d : ℕ) :
    ∑ j ∈ Finset.Ico L d, prob j ≤ (1 / 2 : ℝ) ^ L := by
  by_cases hLd : L ≤ d
  · have hshift : ∑ j ∈ Finset.Ico L d, prob j =
        (1 / 2 : ℝ) ^ L * ∑ i ∈ Finset.range (d - L), (1 / 2 : ℝ) ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      unfold prob
      rw [← pow_add, show L + (i + 1) = L + i + 1 by omega]
    rw [hshift]
    have hgeom : ∑ i ∈ Finset.range (d - L), (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
      have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [h]
      have : 0 ≤ (1 / 2 : ℝ) ^ (d - L) := by positivity
      linarith
    exact mul_le_of_le_one_right (by positivity) hgeom
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma mode_le_self (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  by_cases hn : n = 0
  · subst hn
    have h2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · have h2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : (n + 1) / 2 ^ (j + 1) ≤ (n + 1) / 2 := Nat.div_le_div_left h2 (by norm_num)
    omega

private lemma modalMass_bounds (n : ℕ) :
    let L := Nat.log 2 (n + 1)
    0 < cylinder n prob (mode n) L ∧
    cylinder n prob (mode n) L * Real.exp (-4) ≤ modalMass n ∧
    modalMass n ≤ cylinder n prob (mode n) L := by
  intro L
  have hcyl_pos : 0 < cylinder n prob (mode n) L := by
    unfold cylinder
    apply Finset.prod_pos
    intro j _
    unfold binMass
    have hp : 0 < prob j := prob_pos j
    have h1p : 0 < 1 - prob j := by linarith [prob_le_half j]
    have hch : 0 < (n.choose (mode n j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (mode_le_self n j)
    positivity
  have hle : modalMass n ≤ cylinder n prob (mode n) L :=
    ciInf_le ⟨0, Set.forall_mem_range.mpr (cylinder_nonneg n (mode n))⟩ L
  have hge : cylinder n prob (mode n) L * Real.exp (-4) ≤ modalMass n := by
    unfold modalMass pointMass
    apply le_ciInf
    intro d
    by_cases hdL : d ≤ L
    · have h1 : cylinder n prob (mode n) L ≤ cylinder n prob (mode n) d :=
        cylinder_antitone n (mode n) hdL
      have hexp : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      calc cylinder n prob (mode n) L * Real.exp (-4)
          ≤ cylinder n prob (mode n) L * 1 := mul_le_mul_of_nonneg_left hexp hcyl_pos.le
        _ = cylinder n prob (mode n) L := mul_one _
        _ ≤ cylinder n prob (mode n) d := h1
    · have hLd : L ≤ d := by omega
      have hsplit : cylinder n prob (mode n) d =
          cylinder n prob (mode n) L *
            ∏ j ∈ Finset.Ico L d, binMass n (prob j) (mode n j) := by
        unfold cylinder
        rw [Finset.prod_range_mul_prod_Ico _ hLd]
      rw [hsplit]
      apply mul_le_mul_of_nonneg_left _ hcyl_pos.le
      have htail : Real.exp (-4) ≤ ∏ j ∈ Finset.Ico L d, binMass n (prob j) (mode n j) := by
        have hterm : ∀ j ∈ Finset.Ico L d,
            Real.exp (-2 * (n : ℝ) * prob j) ≤ binMass n (prob j) (mode n j) := by
          intro j hj
          have hjL : L ≤ j := (Finset.mem_Ico.mp hj).1
          have hpow_gt : n + 1 < 2 ^ (j + 1) := by
            have h1 : n + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
            have h2 : 2 ^ (L + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hmode0 : mode n j = 0 := Nat.div_eq_of_lt hpow_gt
          rw [hmode0]
          unfold binMass
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          have h1 := exp_neg_two_mul_le_one_sub (prob_pos j).le (prob_le_half j)
          calc Real.exp (-2 * (n : ℝ) * prob j)
              = Real.exp ((n : ℝ) * (-2 * prob j)) := by ring_nf
            _ = (Real.exp (-2 * prob j)) ^ n := by rw [Real.exp_nat_mul]
            _ ≤ (1 - prob j) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
        have hprod := Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) hterm
        rw [← Real.exp_sum] at hprod
        have hsum_ge : (-4 : ℝ) ≤ ∑ j ∈ Finset.Ico L d, (-2 * (n : ℝ) * prob j) := by
          rw [← Finset.mul_sum]
          have hs := sum_prob_Ico_le L d
          have hn_lt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
            have : n + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
            exact_mod_cast (show n < 2 ^ (L + 1) by omega)
          have hprod_lt : (n : ℝ) * (1 / 2 : ℝ) ^ L ≤ 2 := by
            have h2 : (2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ L = 2 := by
              rw [pow_succ, mul_assoc, mul_comm (2 : ℝ), ← mul_assoc, ← mul_pow]
              norm_num
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L by positivity]
          have : (n : ℝ) * ∑ j ∈ Finset.Ico L d, prob j ≤ 2 :=
            (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans hprod_lt
          linarith
        exact (Real.exp_le_exp.mpr hsum_ge).trans hprod
      exact htail
  exact ⟨hcyl_pos, hge, hle⟩

theorem modalMass_pos (n : ℕ) : 0 < modalMass n := by
  obtain ⟨hpos, hge, _⟩ := modalMass_bounds n
  exact lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _)) hge

/-! ### Step 2: Binomial mode maximality, Chebyshev lower bound, and local-ratio upper bound -/

private lemma binMass_succ_mul (n : ℕ) (p : ℝ) (m : ℕ) (hm : m < n) :
    ((m + 1 : ℕ) : ℝ) * (1 - p) * binMass n p (m + 1) =
      ((n - m : ℕ) : ℝ) * p * binMass n p m := by
  unfold binMass
  have hch : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
    have := Nat.choose_succ_right_eq n m
    linarith
  have hch_r : ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) = ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast hch
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hpow : (1 - p) ^ (n - m) = (1 - p) ^ (n - (m + 1)) * (1 - p) := by
    rw [← pow_succ, hsub]
  rw [pow_succ p m, hpow]
  linear_combination p ^ m * p * ((1 - p) ^ (n - (m + 1)) * (1 - p)) * hch_r

private lemma binMass_mode_max (n j m : ℕ) :
    binMass n (prob j) m ≤ binMass n (prob j) (mode n j) := by
  let p := prob j
  let k := mode n j
  have hp0 : 0 < p := prob_pos j
  have hp1 : 0 < 1 - p := by linarith [prob_le_half j]
  have hstep_le : ∀ r : ℕ, r < k → binMass n p r ≤ binMass n p (r + 1) := by
    intro r hr
    have hrn : r < n := lt_of_lt_of_le hr (mode_le_self n j)
    have hmul := binMass_succ_mul n p r hrn
    have hr_le : (r + 1) * 2 ^ (j + 1) ≤ n + 1 := by
      have : r + 1 ≤ (n + 1) / 2 ^ (j + 1) := hr
      exact (Nat.le_div_iff_mul_le (by positivity)).mp this
    have hr_real : ((r + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p := by
      have h1 : ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
      have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by
        dsimp [p, prob]; rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
    have hcoeff : ((r + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - r : ℕ) : ℝ) * p := by
      have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn.le
      rw [hsub]; push_cast at hr_real ⊢; linarith
    have hpos_lhs : 0 < ((r + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hnn : 0 ≤ binMass n p r := binMass_nonneg n p hp0.le (by linarith) r
    nlinarith
  have hstep_ge : ∀ r : ℕ, k ≤ r → binMass n p (r + 1) ≤ binMass n p r := by
    intro r hr
    by_cases hrn : r < n
    · have hmul := binMass_succ_mul n p r hrn
      have hr_gt : n + 1 < (r + 1) * 2 ^ (j + 1) := by
        have : (n + 1) / 2 ^ (j + 1) < r + 1 := by dsimp [k, mode] at hr; omega
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mp this
      have hr_real : ((n + 1 : ℕ) : ℝ) * p ≤ ((r + 1 : ℕ) : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) := by exact_mod_cast hr_gt.le
        have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by
          dsimp [p, prob]; rw [← mul_pow]; norm_num
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
      have hcoeff : ((n - r : ℕ) : ℝ) * p ≤ ((r + 1 : ℕ) : ℝ) * (1 - p) := by
        have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn.le
        rw [hsub]; push_cast at hr_real ⊢; linarith
      have hpos_lhs : 0 < ((r + 1 : ℕ) : ℝ) * (1 - p) := by positivity
      have hnn : 0 ≤ binMass n p r := binMass_nonneg n p hp0.le (by linarith) r
      nlinarith
    · have h0 : binMass n p (r + 1) = 0 := by
        unfold binMass; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [h0]
      exact binMass_nonneg n p hp0.le (by linarith) r
  rcases le_total m k with hmk | hkm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    have hind : ∀ r : ℕ, r ≤ d → binMass n p m ≤ binMass n p (m + r) := by
      intro r
      induction r with
      | zero => intro _; exact le_rfl
      | succ r ih =>
        intro hr
        exact (ih (by omega)).trans (hstep_le (m + r) (by omega))
    have h1 := hind d le_rfl
    rwa [← hd] at h1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (hstep_ge (k + d) (by omega)).trans ih

private lemma binMass_sum_one (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), binMass n p m = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro m _
  unfold binMass; ring

private lemma binMass_sum_mean (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * binMass n p m = (n : ℝ) * p := by
  cases n with
  | zero => simp [binMass]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        ((m + 1 : ℕ) : ℝ) * binMass (n + 1) p (m + 1) = ((n + 1 : ℕ) : ℝ) * p * binMass n p m := by
      intro m _
      unfold binMass
      have hch : (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
        have := Nat.add_one_mul_choose_eq n m
        linarith
      have hch_r : ((m + 1 : ℕ) : ℝ) * ((n + 1).choose (m + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) := by exact_mod_cast hch
      rw [pow_succ p m, Nat.succ_sub_succ_eq_sub]
      linear_combination p ^ m * (1 - p) ^ (n - m) * p * hch_r
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binMass_sum_one, mul_one]

private lemma binMass_sum_falling2 (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * ((m : ℝ) - 1) * binMass n p m =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  cases n with
  | zero => simp [binMass]
  | succ n =>
    cases n with
    | zero => simp [Finset.sum_range_succ, binMass]
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
      have hterm : ∀ m ∈ Finset.range (n + 1),
          ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) * binMass (n + 2) p (m + 2) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binMass n p m := by
        intro m _
        unfold binMass
        have h1 : (m + 2) * (n + 2).choose (m + 2) = (n + 2) * (n + 1).choose (m + 1) := by
          have := Nat.add_one_mul_choose_eq (n + 1) (m + 1); linarith
        have h2 : (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
          have := Nat.add_one_mul_choose_eq n m; linarith
        have hch : (m + 2) * (m + 1) * (n + 2).choose (m + 2) = (n + 2) * (n + 1) * n.choose m := by
          nlinarith
        have hch_r : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((n + 2).choose (m + 2) : ℝ) =
            ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) := by exact_mod_cast hch
        have hp2 : p ^ (m + 2) = p ^ m * p ^ 2 := by ring
        have hsub : n + 2 - (m + 2) = n - m := by omega
        rw [hp2, hsub]
        push_cast at hch_r ⊢
        linear_combination p ^ m * (1 - p) ^ (n - m) * p ^ 2 * hch_r
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binMass_sum_one, mul_one]
      push_cast; ring

private lemma binMass_sum_var (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m =
      (n : ℝ) * p * (1 - p) := by
  have hexp : ∀ m : ℕ, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m =
      (m : ℝ) * ((m : ℝ) - 1) * binMass n p m +
      (1 - 2 * (n : ℝ) * p) * ((m : ℝ) * binMass n p m) +
      ((n : ℝ) * p) ^ 2 * binMass n p m := fun m => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    binMass_sum_falling2, binMass_sum_mean, binMass_sum_one]
  ring

private lemma binMass_mode_lower (n j : ℕ) (hn : 2 ≤ n) (hj : j < Nat.log 2 (n + 1)) :
    3 / (32 * Real.sqrt ((n : ℝ) * prob j)) ≤ binMass n (prob j) (mode n j) := by
  let p := prob j
  have hp0 : 0 < p := prob_pos j
  have hp1 : p ≤ 1 / 2 := prob_le_half j
  have hnp_ge : (1 / 4 : ℝ) ≤ (n : ℝ) * p := by
    have hpow : 2 ^ (j + 1) ≤ 2 ^ Nat.log 2 (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have h1 : (2 : ℝ) ^ (j + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast (hpow.trans hle)
    have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by dsimp [p, prob]; rw [← mul_pow]; norm_num
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
  let σ : ℝ := Real.sqrt ((n : ℝ) * p)
  have hσ_ge : (1 / 2 : ℝ) ≤ σ := by
    have : Real.sqrt (1 / 4 : ℝ) ≤ σ := Real.sqrt_le_sqrt hnp_ge
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hσ_pos : 0 < σ := by linarith
  have hσ_sq : σ ^ 2 = (n : ℝ) * p := Real.sq_sqrt (by linarith)
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun m => |(m : ℝ) - (n : ℝ) * p| ≤ 2 * σ)
  let Sc : Finset ℕ := (Finset.range (n + 1)).filter (fun m => ¬ (|(m : ℝ) - (n : ℝ) * p| ≤ 2 * σ))
  have hsum_split : ∑ m ∈ S, binMass n p m + ∑ m ∈ Sc, binMass n p m = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, binMass_sum_one]
  have hSc_le : ∑ m ∈ Sc, binMass n p m ≤ 1 / 4 := by
    have h1 : ∑ m ∈ Sc, (4 * σ ^ 2) * binMass n p m ≤
        ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
      calc ∑ m ∈ Sc, (4 * σ ^ 2) * binMass n p m
          ≤ ∑ m ∈ Sc, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
            apply Finset.sum_le_sum
            intro m hm
            have hgt : 2 * σ < |(m : ℝ) - (n : ℝ) * p| := lt_of_not_ge (Finset.mem_filter.mp hm).2
            have hsq : 4 * σ ^ 2 ≤ ((m : ℝ) - (n : ℝ) * p) ^ 2 := by
              have h1 := sq_le_sq.mpr (show |2 * σ| ≤ |(m : ℝ) - (n : ℝ) * p| by
                rw [abs_of_pos (by positivity)]; exact hgt.le)
              nlinarith
            exact mul_le_mul_of_nonneg_right hsq (binMass_nonneg n p hp0.le (by linarith) m)
        _ ≤ ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m _ _
            exact mul_nonneg (sq_nonneg _) (binMass_nonneg n p hp0.le (by linarith) m)
    rw [← Finset.mul_sum, binMass_sum_var, hσ_sq] at h1
    have hnp_pos : 0 < (n : ℝ) * p := by linarith
    nlinarith
  have hS_ge : (3 / 4 : ℝ) ≤ ∑ m ∈ S, binMass n p m := by linarith
  have hS_card : (S.card : ℝ) ≤ 8 * σ := by
    let a : ℕ := ⌊(n : ℝ) * p - 2 * σ⌋₊
    let b : ℕ := ⌊(n : ℝ) * p + 2 * σ⌋₊
    have hsub : S ⊆ Finset.Icc a b := by
      intro m hm
      have habs : |(m : ℝ) - (n : ℝ) * p| ≤ 2 * σ := (Finset.mem_filter.mp hm).2
      rw [abs_le] at habs
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.floor_le_of_le (by linarith)
      · exact Nat.le_floor (by linarith)
    have hcard_le : S.card ≤ b + 1 - a := by
      have := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
      exact this
    have hb_le : (b : ℝ) ≤ (n : ℝ) * p + 2 * σ := Nat.floor_le (by positivity)
    have ha_ge : (n : ℝ) * p - 2 * σ - 1 ≤ (a : ℝ) := by
      by_cases hneg : (n : ℝ) * p - 2 * σ < 0
      · have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        linarith
      · push Not at hneg
        linarith [Nat.lt_floor_add_one ((n : ℝ) * p - 2 * σ)]
    have hcard_r : (S.card : ℝ) ≤ 8 * σ := by
      by_cases hab : a ≤ b + 1
      · have h1 : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rw [Nat.cast_sub hab] at h1
        push_cast at h1
        linarith
      · have : b + 1 - a = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [this] at hcard_le
        have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero hcard_le
        rw [hS0, Nat.cast_zero]
        positivity
    exact hcard_r
  have hS_le : ∑ m ∈ S, binMass n p m ≤ (S.card : ℝ) * binMass n p (mode n j) := by
    calc ∑ m ∈ S, binMass n p m
        ≤ ∑ _m ∈ S, binMass n p (mode n j) := Finset.sum_le_sum (fun m _ => binMass_mode_max n j m)
      _ = (S.card : ℝ) * binMass n p (mode n j) := by simp
  have hpeak_nn : 0 ≤ binMass n p (mode n j) := binMass_nonneg n p hp0.le (by linarith) _
  have hprod : (3 / 4 : ℝ) ≤ (8 * σ) * binMass n p (mode n j) :=
    hS_ge.trans (hS_le.trans (mul_le_mul_of_nonneg_right hS_card hpeak_nn))
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma binMass_mode_upper (n j : ℕ) (hn : 2 ≤ n) (hj : j < Nat.log 2 (n + 1)) :
    binMass n (prob j) (mode n j) ≤ 64 / Real.sqrt ((n : ℝ) * prob j) := by
  let p := prob j
  let k := mode n j
  have hp0 : 0 < p := prob_pos j
  have hp1 : p ≤ 1 / 2 := prob_le_half j
  have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have hnp_pos : 0 < (n : ℝ) * p := by positivity
  by_cases hk16 : k < 16
  · have hle1 : binMass n p k ≤ 1 := binMass_le_one n p hp0.le (by linarith) k
    have hnp_lt : (n : ℝ) * p ≤ 16 := by
      have hdiv : (n + 1) / 2 ^ (j + 1) < 16 := hk16
      have hlt : n + 1 < 16 * 2 ^ (j + 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mp hdiv
      have h1 : (n : ℝ) ≤ 16 * (2 : ℝ) ^ (j + 1) := by exact_mod_cast (show n ≤ 16 * 2 ^ (j + 1) by omega)
      have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by dsimp [p, prob]; rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
    have hsq_le : Real.sqrt ((n : ℝ) * p) ≤ 4 := by
      calc Real.sqrt ((n : ℝ) * p) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hnp_lt
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hnp_pos)]
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * p)]
  · push Not at hk16
    -- Take m = ⌊√(k / 4)⌋ ≥ 2; show all m terms binMass n p (k + r) (0 ≤ r < m) are ≥ exp(-2) * binMass n p k
    let m : ℕ := Nat.sqrt (k / 4)
    have hm_ge2 : 2 ≤ m := by
      have : 4 ≤ k / 4 := by omega
      have h2 : 2 * 2 ≤ k / 4 := by omega
      exact Nat.le_sqrt.mpr h2
    have hm_sq : m * m ≤ k / 4 := Nat.sqrt_le (k / 4)
    have hkm_le : k + m ≤ n := by
      -- Since k = (n+1)/2^(j+1) ≤ (n+1)/2, n - k ≥ (n-1)/2 ≥ k - 1 ≥ m
      have h2k : 2 * k ≤ n + 1 := by
        have h1 : k ≤ (n + 1) / 2 := Nat.div_le_div_left (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
        omega
      have hm_lt_k : 4 * m ≤ k := by
        have : 4 * (m * m) ≤ k := by omega
        nlinarith
      omega
    have hratio : ∀ r : ℕ, r < m →
        Real.exp (-4 * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) * binMass n p (k + r) ≤ binMass n p (k + r + 1) := by
      intro r hr
      have hkr_lt : k + r < n := by omega
      have hmul := binMass_succ_mul n p (k + r) hkr_lt
      have hkp_ge : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p := by
        have h1 : k * 2 ^ (j + 1) ≤ n + 1 := Nat.div_mul_le_self (n + 1) (2 ^ (j + 1))
        have h1r : (k : ℝ) * (2 : ℝ) ^ (j + 1) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by dsimp [p, prob]; rw [← mul_pow]; norm_num
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
      have hkp_le : ((n + 1 : ℕ) : ℝ) * p - 1 ≤ (k : ℝ) := by
        have h1 : n + 1 < (k + 1) * 2 ^ (j + 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self k)
        have h1r : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) := by exact_mod_cast h1.le
        have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by dsimp [p, prob]; rw [← mul_pow]; norm_num
        push_cast at h1r ⊢
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
      -- (n - (k+r)) * p / ((k+r+1)*(1-p)) = 1 - ((k+r+1) - (n+1)*p) / ((k+r+1)*(1-p))
      -- ≥ 1 - (r + 1) / (k * (1/2)) = 1 - 2*(r+1)/k ≥ exp(-4*(r+1)/k) since 2*(r+1)/k ≤ 1/2!
      have hx_le : 2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / 2 := by
        have h4m : 4 * m ≤ k := by
          have : 4 * (m * m) ≤ k := by omega
          nlinarith
        have h4r : 4 * (r + 1) ≤ k := by omega
        have h4r_r : 4 * ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4r
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
        linarith
      have hexp := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) hx_le
      have hexp' : Real.exp (-4 * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 - 2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ) := by
        have : -4 * ((r + 1 : ℕ) : ℝ) / (k : ℝ) = -2 * (2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by ring
        rwa [this]
      have hfrac : 1 - 2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ) ≤
          ((n - (k + r) : ℕ) : ℝ) * p / (((k + r + 1 : ℕ) : ℝ) * (1 - p)) := by
        have hden_pos : 0 < ((k + r + 1 : ℕ) : ℝ) * (1 - p) := by positivity
        rw [le_div_iff₀ hden_pos]
        have hsub : ((n - (k + r) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - (r : ℝ) := by
          rw [Nat.cast_sub hkr_lt.le]; push_cast; ring
        rw [hsub]
        have hdiff : ((k + r + 1 : ℕ) : ℝ) * (1 - p) - ((n : ℝ) - (k : ℝ) - (r : ℝ)) * p ≤
            ((r + 1 : ℕ) : ℝ) := by
          push_cast at hkp_ge ⊢; linarith
        have hk_le : (k : ℝ) ≤ ((k + r + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ k + r + 1 by omega)
        have h2rk : ((r + 1 : ℕ) : ℝ) ≤ (2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) * (((k + r + 1 : ℕ) : ℝ) * (1 - p)) := by
          have hr1 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
          have hk2 : (k : ℝ) ≤ 2 * (((k + r + 1 : ℕ) : ℝ) * (1 - p)) := by nlinarith
          have h1 : (k : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) * (((k + r + 1 : ℕ) : ℝ) * (1 - p)) := by
            nlinarith
          have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
          rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
          linarith
        linarith
      have hnn : 0 ≤ binMass n p (k + r) := binMass_nonneg n p hp0.le (by linarith) _
      have hden_pos : 0 < ((k + r + 1 : ℕ) : ℝ) * (1 - p) := by positivity
      have hstep : (1 - 2 * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) * binMass n p (k + r) ≤ binMass n p (k + r + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hfrac hnn
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos] at h1
        nlinarith
      exact (mul_le_mul_of_nonneg_right hexp' hnn).trans hstep
    have hge_term : ∀ r : ℕ, r < m → Real.exp (-2) * binMass n p k ≤ binMass n p (k + r) := by
      intro r hr
      -- By induction on r: binMass n p (k + r) ≥ exp(-2 * r * (r + 1) / k) * binMass n p k
      have hind : ∀ t : ℕ, t ≤ m →
          Real.exp (-(2 * (t : ℝ) * ((t : ℝ) + 1) / (k : ℝ))) * binMass n p k ≤ binMass n p (k + t) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hst := hratio t (by omega)
          have h1 := (mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le).trans hst
          rw [← mul_assoc, ← Real.exp_add] at h1
          have hexp_eq : -4 * ((t + 1 : ℕ) : ℝ) / (k : ℝ) + -(2 * (t : ℝ) * ((t : ℝ) + 1) / (k : ℝ)) =
              -(2 * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) / (k : ℝ)) := by
            push_cast; ring
          rwa [hexp_eq] at h1
      have h1 := hind r (by omega)
      have h2 : (-2 : ℝ) ≤ -(2 * (r : ℝ) * ((r : ℝ) + 1) / (k : ℝ)) := by
        have hrr : r * (r + 1) ≤ m * m := by nlinarith
        have hrr_k : r * (r + 1) ≤ k / 4 := hrr.trans hm_sq
        have hrr_r : 2 * (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * (k : ℝ) := by
          have : r * (r + 1) ≤ k := hrr_k.trans (Nat.div_le_self k 4)
          have : (r : ℝ) * ((r : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        rw [neg_le_neg_iff, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
        exact hrr_r
      have hnn : 0 ≤ binMass n p k := binMass_nonneg n p hp0.le (by linarith) _
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) hnn).trans h1
    have hsum_le1 : ∑ r ∈ Finset.range m, binMass n p (k + r) ≤ 1 := by
      have hsub : (Finset.range m).image (fun r => k + r) ⊆ Finset.range (n + 1) := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => binMass_nonneg n p hp0.le (by linarith) x)
      rw [binMass_sum_one, Finset.sum_image (fun a _ b _ h => by omega)] at h1
      exact h1
    have hsum_ge : (m : ℝ) * Real.exp (-2) * binMass n p k ≤ ∑ r ∈ Finset.range m, binMass n p (k + r) := by
      calc (m : ℝ) * Real.exp (-2) * binMass n p k
          = ∑ _r ∈ Finset.range m, (Real.exp (-2) * binMass n p k) := by simp [mul_assoc]
        _ ≤ ∑ r ∈ Finset.range m, binMass n p (k + r) :=
            Finset.sum_le_sum (fun r hr => hge_term r (Finset.mem_range.mp hr))
    have hpeak_le : binMass n p k ≤ Real.exp 2 / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [le_div_iff₀ hm_pos]
      have h1 : (m : ℝ) * binMass n p k * Real.exp (-2) ≤ 1 := by linarith
      have hexp2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (2 : ℝ)]
    -- Compare exp 2 / m ≤ 64 / √(n * p):
    have hexp2_le : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hnp_le_2k : (n : ℝ) * p ≤ 2 * (k : ℝ) := by
      have h1 : n + 1 < (k + 1) * 2 ^ (j + 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self k)
      have h1r : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) := by exact_mod_cast (show n ≤ (k + 1) * 2 ^ (j + 1) by omega)
      have h2 : p * (2 : ℝ) ^ (j + 1) = 1 := by dsimp [p, prob]; rw [← mul_pow]; norm_num
      have h3 : (n : ℝ) * p ≤ (k : ℝ) + 1 := by
        push_cast at h1r; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hk_le_m : (k : ℝ) ≤ 16 * (m : ℝ) ^ 2 := by
      have hlt : k / 4 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (k / 4)
      have hk_le : k ≤ 4 * ((m + 1) * (m + 1)) := by omega
      have hkr : (k : ℝ) ≤ 4 * (((m : ℝ) + 1) * ((m : ℝ) + 1)) := by exact_mod_cast hk_le
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      nlinarith
    have hsq_le : Real.sqrt ((n : ℝ) * p) ≤ 8 * (m : ℝ) := by
      have h1 : (n : ℝ) * p ≤ (8 * (m : ℝ)) ^ 2 := by nlinarith
      calc Real.sqrt ((n : ℝ) * p) ≤ Real.sqrt ((8 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 8 * (m : ℝ) := Real.sqrt_sq (by positivity)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * p) := Real.sqrt_pos.mpr hnp_pos
    calc binMass n p k ≤ Real.exp 2 / (m : ℝ) := hpeak_le
      _ ≤ 8 / (m : ℝ) := div_le_div_of_nonneg_right hexp2_le hm_pos.le
      _ ≤ 64 / Real.sqrt ((n : ℝ) * p) := by
          rw [div_le_div_iff₀ hm_pos hsq_pos]
          linarith

/-! ### Step 3: Summing the log bounds over `j < Nat.log 2 (n + 1)` and squeezing -/

private lemma sum_log_np (n : ℕ) (hn : 2 ≤ n) :
    let L := Nat.log 2 (n + 1)
    ∑ j ∈ Finset.range L, Real.log ((n : ℝ) * prob j) =
      (L : ℝ) * Real.log (n : ℝ) - ((L : ℝ) * ((L : ℝ) + 1) / 2) * Real.log 2 := by
  intro L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ j ∈ Finset.range L,
      Real.log ((n : ℝ) * prob j) = Real.log (n : ℝ) - ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
    intro j _
    unfold prob
    rw [Real.log_mul hn_pos.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul]
  congr 1
  have hsum : ∑ j ∈ Finset.range L, ((j + 1 : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
    induction L with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  rw [hsum]

theorem modalMass_asymptotic :
    Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log (n : ℝ)) ^ 2) atTop
      (𝓝 (-(1 / (4 * Real.log 2)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let mainTerm (n : ℕ) : ℝ :=
    -(1 / 2 : ℝ) * (((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log (n : ℝ) -
      (((Nat.log 2 (n + 1) : ℕ) : ℝ) * (((Nat.log 2 (n + 1) : ℕ) : ℝ) + 1) / 2) * Real.log 2)
  have hlog_bounds : ∀ n : ℕ, 2 ≤ n →
      mainTerm n - ((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log (32 / 3) - 4 ≤ Real.log (modalMass n) ∧
      Real.log (modalMass n) ≤ mainTerm n + ((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log 64 := by
    intro n hn
    let L := Nat.log 2 (n + 1)
    obtain ⟨hcyl_pos, hge, hle⟩ := modalMass_bounds n
    have hlog_cyl : Real.log (cylinder n prob (mode n) L) =
        ∑ j ∈ Finset.range L, Real.log (binMass n (prob j) (mode n j)) := by
      unfold cylinder
      rw [Real.log_prod]
      intro j _
      unfold binMass
      have hp : 0 < prob j := prob_pos j
      have h1p : 0 < 1 - prob j := by linarith [prob_le_half j]
      have hch : 0 < (n.choose (mode n j) : ℝ) := by exact_mod_cast Nat.choose_pos (mode_le_self n j)
      positivity
    have hlog_ge_cyl : Real.log (cylinder n prob (mode n) L) - 4 ≤ Real.log (modalMass n) := by
      have h1 := Real.log_le_log (mul_pos hcyl_pos (Real.exp_pos _)) hge
      rw [Real.log_mul hcyl_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hlog_le_cyl : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) L) :=
      Real.log_le_log (modalMass_pos n) hle
    have hsum_lo : mainTerm n - (L : ℝ) * Real.log (32 / 3) ≤
        ∑ j ∈ Finset.range L, Real.log (binMass n (prob j) (mode n j)) := by
      have hterm : ∀ j ∈ Finset.range L,
          -(1 / 2 : ℝ) * Real.log ((n : ℝ) * prob j) - Real.log (32 / 3) ≤
            Real.log (binMass n (prob j) (mode n j)) := by
        intro j hj
        have hnp_pos : 0 < (n : ℝ) * prob j := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          exact mul_pos this (prob_pos j)
        have hlo := binMass_mode_lower n j hn (Finset.mem_range.mp hj)
        have h1 := Real.log_le_log (by positivity) hlo
        rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hnp_pos).ne',
          Real.log_sqrt hnp_pos.le] at h1
        rw [Real.log_div (by norm_num) (by norm_num)]
        linarith
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_log_np n hn, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at h1
      exact h1
    have hsum_hi : ∑ j ∈ Finset.range L, Real.log (binMass n (prob j) (mode n j)) ≤
        mainTerm n + (L : ℝ) * Real.log 64 := by
      have hterm : ∀ j ∈ Finset.range L,
          Real.log (binMass n (prob j) (mode n j)) ≤
            -(1 / 2 : ℝ) * Real.log ((n : ℝ) * prob j) + Real.log 64 := by
        intro j hj
        have hnp_pos : 0 < (n : ℝ) * prob j := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          exact mul_pos this (prob_pos j)
        have hbm_pos : 0 < binMass n (prob j) (mode n j) := by
          unfold binMass
          have hp : 0 < prob j := prob_pos j
          have h1p : 0 < 1 - prob j := by linarith [prob_le_half j]
          have hch : 0 < (n.choose (mode n j) : ℝ) := by exact_mod_cast Nat.choose_pos (mode_le_self n j)
          positivity
        have hhi := binMass_mode_upper n j hn (Finset.mem_range.mp hj)
        have h1 := Real.log_le_log hbm_pos hhi
        rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr hnp_pos).ne', Real.log_sqrt hnp_pos.le] at h1
        linarith
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_log_np n hn, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at h1
      exact h1
    rw [hlog_cyl] at hlog_ge_cyl hlog_le_cyl
    exact ⟨by linarith, by linarith⟩
  -- Now show L / log n → 1 / log 2 as n → ∞
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_tend
  have hL_ratio : Tendsto (fun n : ℕ => ((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (1 / Real.log 2)) := by
    -- log (n + 1) / log 2 - 1 ≤ L ≤ log (n + 1) / log 2
    have hlo : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / Real.log 2 - 1) / Real.log (n : ℝ))
        atTop (𝓝 (1 / Real.log 2)) := by
      have h1 : Tendsto (fun n : ℕ => 1 / Real.log 2 - (Real.log (n : ℝ))⁻¹) atTop (𝓝 (1 / Real.log 2 - 0)) :=
        tendsto_const_nhds.sub hinv_log
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      field_simp
    have hhi : Tendsto (fun n : ℕ => (Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2) / Real.log (n : ℝ))
        atTop (𝓝 (1 / Real.log 2)) := by
      -- log (n + 1) ≤ log (2 * n) = log 2 + log n for n ≥ 1
      have hhi2 : Tendsto (fun n : ℕ => 1 / Real.log 2 + (Real.log (n : ℝ))⁻¹) atTop (𝓝 (1 / Real.log 2 + 0)) :=
        tendsto_const_nhds.add hinv_log
      rw [add_zero] at hhi2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 1 / Real.log 2) tendsto_const_nhds hhi2 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        rw [div_div, le_div_iff₀ (mul_pos hlog2_pos hln)]
        have : (1 / Real.log 2) * (Real.log 2 * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hle : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + Real.log 2 := by
          rw [← Real.log_mul (by positivity) (by norm_num)]
          apply Real.log_le_log (by positivity)
          have : (n + 1 : ℕ) ≤ n * 2 := by omega
          exact_mod_cast this
        rw [div_div, div_le_iff₀ (mul_pos hlog2_pos hln)]
        have : (1 / Real.log 2 + (Real.log (n : ℝ))⁻¹) * (Real.log 2 * Real.log (n : ℝ)) =
            Real.log (n : ℝ) + Real.log 2 := by field_simp
        linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      apply div_le_div_of_nonneg_right _ hln.le
      have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) := by
        exact_mod_cast (show n < 2 ^ (Nat.log 2 (n + 1) + 1) by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1); omega)
      have hlog_lt := Real.log_le_log (by positivity) hlt.le
      rw [Real.log_pow] at hlog_lt
      push_cast at hlog_lt
      rw [sub_le_iff_le_add, div_le_iff₀ hlog2_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      apply div_le_div_of_nonneg_right _ hln.le
      have hle : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hlog_le
      exact (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hmain_tend : Tendsto (fun n : ℕ => mainTerm n / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have hcalc : Tendsto (fun n : ℕ =>
        -(1 / 2 : ℝ) * (((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ) -
          (1 / 2 : ℝ) * (((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ)) ^ 2 * Real.log 2 -
          (1 / 2 : ℝ) * (((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ))⁻¹ * Real.log 2))
        atTop (𝓝 (-(1 / 2 : ℝ) * (1 / Real.log 2 - (1 / 2 : ℝ) * (1 / Real.log 2) ^ 2 * Real.log 2 -
          (1 / 2 : ℝ) * (1 / Real.log 2) * 0 * Real.log 2))) := by
      exact tendsto_const_nhds.mul
        ((hL_ratio.sub ((tendsto_const_nhds.mul (hL_ratio.pow 2)).mul tendsto_const_nhds)).sub
          (((tendsto_const_nhds.mul hL_ratio).mul hinv_log).mul tendsto_const_nhds))
    have hval : -(1 / 2 : ℝ) * (1 / Real.log 2 - (1 / 2 : ℝ) * (1 / Real.log 2) ^ 2 * Real.log 2 -
        (1 / 2 : ℝ) * (1 / Real.log 2) * 0 * Real.log 2) = -(1 / (4 * Real.log 2)) := by
      field_simp; ring
    rw [hval] at hcalc
    refine hcalc.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    dsimp [mainTerm]
    field_simp; ring
  have herr1 : Tendsto (fun n : ℕ =>
      (((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log (32 / 3) + 4) / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ)) * Real.log (32 / 3) * (Real.log (n : ℝ))⁻¹ +
        4 * ((Real.log (n : ℝ))⁻¹) ^ 2) atTop (𝓝 ((1 / Real.log 2) * Real.log (32 / 3) * 0 + 4 * 0 ^ 2)) :=
      ((hL_ratio.mul tendsto_const_nhds).mul hinv_log).add (tendsto_const_nhds.mul (hinv_log.pow 2))
    simp only [mul_zero, zero_pow two_ne_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp
  have herr2 : Tendsto (fun n : ℕ =>
      (((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log 64) / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (((Nat.log 2 (n + 1) : ℕ) : ℝ) / Real.log (n : ℝ)) * Real.log 64 * (Real.log (n : ℝ))⁻¹)
        atTop (𝓝 ((1 / Real.log 2) * Real.log 64 * 0)) :=
      (hL_ratio.mul tendsto_const_nhds).mul hinv_log
    simp only [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp
  have hlo_all : Tendsto (fun n : ℕ =>
      (mainTerm n - ((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log (32 / 3) - 4) / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have h := hmain_tend.sub herr1
    rw [sub_zero] at h
    exact h.congr (fun n => by ring)
  have hhi_all : Tendsto (fun n : ℕ =>
      (mainTerm n + ((Nat.log 2 (n + 1) : ℕ) : ℝ) * Real.log 64) / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have h := hmain_tend.add herr2
    rw [add_zero] at h
    exact h.congr (fun n => by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_all hhi_all ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (hlog_bounds n hn).1 (sq_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (hlog_bounds n hn).2 (sq_nonneg _)

end Mo190458H3

theorem OMA.solution : OMA.R_mo_190458_R1.H3 :=
  ⟨Mo190458H3.modalMass_pos, Mo190458H3.modalMass_asymptotic⟩
