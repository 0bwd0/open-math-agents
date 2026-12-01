import OMAStatements.S_mo_428554
import Mathlib

open OMA.S_mo_428554

private lemma inv_pow_sub_inv_pow {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℕ) :
    (1 : ℝ) / a ^ r - 1 / b ^ r =
      (b - a) * ∑ m ∈ Finset.range r, (1 : ℝ) / (a ^ (r - m) * b ^ (m + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ m ∈ Finset.range r, (1 : ℝ) / (a ^ (r + 1 - (m + 1)) * b ^ (m + 1 + 1)) =
          (1 / b) * ∑ m ∈ Finset.range r, (1 : ℝ) / (a ^ (r - m) * b ^ (m + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsub : r + 1 - (m + 1) = r - m := by omega
      rw [hsub]
      ring
    rw [hshift, mul_add]
    have hmul :
        (b - a) * ((1 / b) * ∑ m ∈ Finset.range r, (1 : ℝ) / (a ^ (r - m) * b ^ (m + 1))) =
          (1 / b) * ((1 : ℝ) / a ^ r - 1 / b ^ r) := by
      rw [← mul_assoc, mul_comm (b - a) (1 / b), mul_assoc, ← ih]
    rw [hmul]
    simp only [Nat.sub_zero, zero_add, pow_one]
    have har : a ^ r ≠ 0 := pow_ne_zero r ha
    have hbr : b ^ r ≠ 0 := pow_ne_zero r hb
    field_simp
    ring

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h1

private lemma summable_H_ext_div_term {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun j : ℕ =>
      ∑ m ∈ Finset.range r, (1 : ℝ) / (((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + t) ^ (m + 1))) := by
  refine Summable.of_nonneg_of_le (f := fun j : ℕ => (r : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2))
    (fun j => Finset.sum_nonneg fun m _ => by positivity)
    (fun j => ?_)
    (summable_one_div_nat_add_one_sq.mul_left (r : ℝ))
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  calc
    ∑ m ∈ Finset.range r, (1 : ℝ) / (((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + t) ^ (m + 1))
        ≤ ∑ _m ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmr : m < r := Finset.mem_range.mp hm
          have hden1 : ((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1) ^ (m + 1) ≤
              ((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + t) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)) (by positivity)
          have hpow : ((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1) ^ (m + 1) =
              ((j : ℝ) + 1) ^ (r + 1) := by
            rw [← pow_add]
            congr 1
            omega
          have hsq : ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ (r + 1) :=
            pow_le_pow_right₀ h1 (by omega)
          have hden : ((j : ℝ) + 1) ^ 2 ≤
              ((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + t) ^ (m + 1) := by
            linarith
          exact one_div_le_one_div_of_le (by positivity) hden
    _ = (r : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma summable_H_ext_term {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ r - (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r) := by
  have heq : (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ r - (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r) =
      fun j : ℕ =>
        x * ∑ m ∈ Finset.range r,
          (1 : ℝ) / (((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + x) ^ (m + 1)) := by
    ext j
    have ha : (j : ℝ) + 1 ≠ 0 := by positivity
    have hb : (j : ℝ) + 1 + x ≠ 0 := by positivity
    rw [inv_pow_sub_inv_pow ha hb r]
    ring_nf
  rw [heq]
  exact (summable_H_ext_div_term hr hx).mul_left x

private lemma H_ext_div_eq {r : ℕ} {t : ℝ} (ht : 0 < t) :
    H_ext r t / t =
      ∑' j : ℕ, ∑ m ∈ Finset.range r,
        (1 : ℝ) / (((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + t) ^ (m + 1)) := by
  unfold H_ext
  have heq : (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ r - (1 : ℝ) / ((j : ℝ) + 1 + t) ^ r) =
      fun j : ℕ =>
        t * ∑ m ∈ Finset.range r,
          (1 : ℝ) / (((j : ℝ) + 1) ^ (r - m) * ((j : ℝ) + 1 + t) ^ (m + 1)) := by
    ext j
    have ha : (j : ℝ) + 1 ≠ 0 := by positivity
    have hb : (j : ℝ) + 1 + t ≠ 0 := by positivity
    rw [inv_pow_sub_inv_pow ha hb r]
    ring_nf
  rw [heq, tsum_mul_left, mul_div_cancel_left₀ _ (ne_of_gt ht)]

private lemma H_ext_div_nonneg {r : ℕ} {t : ℝ} (ht : 0 < t) :
    0 ≤ H_ext r t / t := by
  rw [H_ext_div_eq ht]
  exact tsum_nonneg fun j => Finset.sum_nonneg fun m _ => by positivity

private lemma H_ext_div_antitone {r : ℕ} (hr : 1 ≤ r) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    H_ext r t₂ / t₂ ≤ H_ext r t₁ / t₁ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  rw [H_ext_div_eq ht₁, H_ext_div_eq ht₂]
  refine (summable_H_ext_div_term hr (le_of_lt ht₂)).tsum_le_tsum (fun j => ?_)
    (summable_H_ext_div_term hr (le_of_lt ht₁))
  refine Finset.sum_le_sum fun m _ => ?_
  refine one_div_le_one_div_of_le (by positivity) ?_
  gcongr

private lemma H_ext_zero (r : ℕ) : H_ext r 0 = 0 := by
  simp [H_ext]

private lemma H_ext_nonneg {r : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ H_ext r x := by
  unfold H_ext
  refine tsum_nonneg fun j => ?_
  have h2 : ((j : ℝ) + 1) ^ r ≤ ((j : ℝ) + 1 + x) ^ r :=
    pow_le_pow_left₀ (by positivity) (by linarith) r
  have h3 : (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r ≤ (1 : ℝ) / ((j : ℝ) + 1) ^ r :=
    one_div_le_one_div_of_le (by positivity) h2
  linarith

private lemma H_ext_monotoneOn {r : ℕ} (hr : 1 ≤ r) : MonotoneOn (H_ext r) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold H_ext
  refine (summable_H_ext_term hr hx).tsum_le_tsum (fun j => ?_) (summable_H_ext_term hr hy)
  have h1 : (0 : ℝ) < (j : ℝ) + 1 + x := by
    have := Set.mem_Ici.mp hx
    positivity
  have h2 : ((j : ℝ) + 1 + x) ^ r ≤ ((j : ℝ) + 1 + y) ^ r := by gcongr
  have h3 : (1 : ℝ) / ((j : ℝ) + 1 + y) ^ r ≤ (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r :=
    one_div_le_one_div_of_le (by positivity) h2
  linarith

private lemma tendsto_one_div_add_pow {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1 + x) ^ r) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 + x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1 + x) ^ r := by
    calc
      (n : ℝ) + 1 ≤ (n : ℝ) + 1 + x := by linarith
      _ = ((n : ℝ) + 1 + x) ^ 1 := (pow_one _).symm
      _ ≤ ((n : ℝ) + 1 + x) ^ r := pow_le_pow_right₀ h1 hr
  exact one_div_le_one_div_of_le (by positivity) h2

private lemma H_ext_add_one {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    H_ext r (x + 1) - H_ext r x = (1 : ℝ) / (x + 1) ^ r := by
  unfold H_ext
  rw [← (summable_H_ext_term hr (by linarith)).tsum_sub (summable_H_ext_term hr hx)]
  have hsimp :
      (fun j : ℕ =>
        ((1 : ℝ) / ((j : ℝ) + 1) ^ r - (1 : ℝ) / ((j : ℝ) + 1 + (x + 1)) ^ r) -
        ((1 : ℝ) / ((j : ℝ) + 1) ^ r - (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r)) =
      fun j : ℕ =>
        (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r - (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1 + x) ^ r := by
    ext j
    push_cast
    ring
  rw [hsimp]
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        ∑ j ∈ Finset.range n,
          ((1 : ℝ) / ((j : ℝ) + 1 + x) ^ r - (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1 + x) ^ r) =
        (1 : ℝ) / (x + 1) ^ r - (1 : ℝ) / ((n : ℝ) + 1 + x) ^ r := by
      intro n
      induction n with
      | zero => simp [add_comm]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    simp_rw [hpart]
    have hlim := (tendsto_const_nhds (x := (1 : ℝ) / (x + 1) ^ r)).sub
      (tendsto_one_div_add_pow hr hx)
    simpa using hlim
  · intro j
    have h1 : (0 : ℝ) < (j : ℝ) + 1 + x := by positivity
    have h2 : ((j : ℝ) + 1 + x) ^ r ≤ (((j + 1 : ℕ) : ℝ) + 1 + x) ^ r := by
      gcongr
      linarith
    have h3 : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1 + x) ^ r ≤ (1 : ℝ) / ((j : ℝ) + 1 + x) ^ r :=
      one_div_le_one_div_of_le (by positivity) h2
    linarith

private lemma H_nat_succ (r n : ℕ) :
    H_nat r (n + 1) = H_nat r n + (1 : ℝ) / ((n : ℝ) + 1) ^ r := by
  unfold H_nat
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  push_cast
  ring

private lemma H_ext_nat {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : H_ext r (n : ℝ) = H_nat r n := by
  induction n with
  | zero =>
    simp [H_ext_zero, H_nat]
  | succ n ih =>
    push_cast
    have h := H_ext_add_one hr (Nat.cast_nonneg (α := ℝ) n)
    rw [H_nat_succ, ← ih]
    linarith

private lemma H_nat_le_one {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : H_nat r n ≤ H_nat 1 n := by
  unfold H_nat
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hpow : (k : ℝ) ^ 1 ≤ (k : ℝ) ^ r := pow_le_pow_right₀ hk1 hr
  exact one_div_le_one_div_of_le (by positivity) hpow

private lemma tendsto_H_nat_one_div :
    Filter.Tendsto (fun n : ℕ => H_nat 1 (n + 1) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (m : ℝ) / ε)
  refine ⟨max m N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnn : 0 ≤ H_nat 1 (n + 1) / ((n : ℝ) + 1) := by
    unfold H_nat
    exact div_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
  rw [abs_of_nonneg hnn]
  have hmn : m ≤ n := le_trans (le_max_left m N) hn
  have hNn : N ≤ n := le_trans (le_max_right m N) hn
  have hsplit : Finset.Icc 1 (n + 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (n + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum_le : H_nat 1 (n + 1) ≤ (m : ℝ) + ((n : ℝ) + 1) / (m : ℝ) := by
    unfold H_nat
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 1 ≤ (m : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 1
            ≤ ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp hk).1
              rw [pow_one]
              exact div_le_one_of_le₀ hk1 (by positivity)
        _ = (m : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc]
              simp
    have h2 : ∑ k ∈ Finset.Icc (m + 1) (n + 1), (1 : ℝ) / (k : ℝ) ^ 1 ≤
        ((n : ℝ) + 1) / (m : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc (m + 1) (n + 1), (1 : ℝ) / (k : ℝ) ^ 1
            ≤ ∑ _k ∈ Finset.Icc (m + 1) (n + 1), (1 : ℝ) / (m : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkm : (m : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast le_of_lt (Nat.lt_of_succ_le (Finset.mem_Icc.mp hk).1)
              have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
              rw [pow_one]
              exact one_div_le_one_div_of_le hmpos hkm
        _ = ((Finset.Icc (m + 1) (n + 1)).card : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) / (m : ℝ) := by
              rw [Nat.card_Icc]
              have hcard : ((n + 1 + 1 - (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
                have : n + 1 + 1 - (m + 1) ≤ n + 1 := by omega
                exact_mod_cast this
              have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
              calc
                ((n + 1 + 1 - (m + 1) : ℕ) : ℝ) * ((1 : ℝ) / (m : ℝ))
                    ≤ ((n : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by gcongr
                _ = ((n : ℝ) + 1) / (m : ℝ) := by ring
    linarith
  have hdiv : H_nat 1 (n + 1) / ((n : ℝ) + 1) ≤ (m : ℝ) / ((n : ℝ) + 1) + 1 / (m : ℝ) := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc
      H_nat 1 (n + 1) / ((n : ℝ) + 1)
          ≤ ((m : ℝ) + ((n : ℝ) + 1) / (m : ℝ)) / ((n : ℝ) + 1) := by gcongr
      _ = (m : ℝ) / ((n : ℝ) + 1) + 1 / (m : ℝ) := by
            have hmne : (m : ℝ) ≠ 0 := by positivity
            have hnne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
  have hterm1 : (m : ℝ) / ((n : ℝ) + 1) < ε / 2 := by
    have h1 : 2 * (m : ℝ) / ε < (n : ℝ) + 1 := by
      have hNn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
      linarith
    have h2 : 2 * (m : ℝ) < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hterm2 : 1 / (m : ℝ) < ε / 2 := by
    have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

private lemma tendsto_H_ext_div_nat {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun n : ℕ => H_ext r ((n : ℝ) + 1) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => H_ext_div_nonneg (by positivity)) (fun n => ?_)
    tendsto_H_nat_one_div
  have heq : H_ext r ((n : ℝ) + 1) = H_nat r (n + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using H_ext_nat hr (n + 1)
  rw [heq]
  exact div_le_div_of_nonneg_right (H_nat_le_one hr (n + 1)) (by positivity)

private lemma sum_range_sub_shift_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (N M : ℕ) :
    ∑ k ∈ Finset.range N, (u k - u (k + M)) ≤ ∑ k ∈ Finset.range M, u k := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.range (N + M), u k =
      (∑ k ∈ Finset.range N, u k) + ∑ k ∈ Finset.range M, u (N + k) :=
    Finset.sum_range_add u N M
  have h2 : ∑ k ∈ Finset.range (M + N), u k =
      (∑ k ∈ Finset.range M, u k) + ∑ k ∈ Finset.range N, u (M + k) :=
    Finset.sum_range_add u M N
  have hcomm : ∑ k ∈ Finset.range (N + M), u k = ∑ k ∈ Finset.range (M + N), u k := by
    rw [Nat.add_comm]
  have hshift : ∑ k ∈ Finset.range N, u (k + M) = ∑ k ∈ Finset.range N, u (M + k) :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
  have hnn : 0 ≤ ∑ k ∈ Finset.range M, u (N + k) := Finset.sum_nonneg fun k _ => hu (N + k)
  linarith

private lemma summable_G_ext_term {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ =>
      H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
      H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x)) := by
  let M : ℕ := Nat.ceil x
  have hxM : x ≤ (M : ℝ) := Nat.le_ceil x
  refine summable_of_sum_range_le
    (c := ∑ k ∈ Finset.range M, H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1))
    (fun k => by
      have h := H_ext_div_antitone hr (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + x)
      linarith)
    (fun N => ?_)
  calc
    ∑ k ∈ Finset.range N,
        (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
          H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x))
        ≤ ∑ k ∈ Finset.range N,
            (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
              H_ext r (((k + M : ℕ) : ℝ) + 1) / (((k + M : ℕ) : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h := H_ext_div_antitone hr
            (by positivity : (0 : ℝ) < (k : ℝ) + 1 + x)
            (by push_cast; linarith : (k : ℝ) + 1 + x ≤ ((k + M : ℕ) : ℝ) + 1)
          linarith
    _ ≤ ∑ k ∈ Finset.range M, H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) :=
          sum_range_sub_shift_le (fun k => H_ext_div_nonneg (by positivity)) N M

private lemma G_ext_add_one {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    G_ext r (x + 1) - G_ext r x = H_ext r (x + 1) / (x + 1) := by
  unfold G_ext
  rw [← (summable_G_ext_term hr (by linarith)).tsum_sub (summable_G_ext_term hr hx)]
  have hsimp :
      (fun k : ℕ =>
        (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
          H_ext r ((k : ℝ) + 1 + (x + 1)) / ((k : ℝ) + 1 + (x + 1))) -
        (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
          H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x))) =
      fun k : ℕ =>
        H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x) -
        H_ext r (((k + 1 : ℕ) : ℝ) + 1 + x) / (((k + 1 : ℕ) : ℝ) + 1 + x) := by
    ext k
    push_cast
    have h1 : (k : ℝ) + 1 + (x + 1) = (k : ℝ) + 1 + 1 + x := by ring
    rw [h1]
    ring
  rw [hsimp]
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        ∑ k ∈ Finset.range n,
          (H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x) -
            H_ext r (((k + 1 : ℕ) : ℝ) + 1 + x) / (((k + 1 : ℕ) : ℝ) + 1 + x)) =
        H_ext r (x + 1) / (x + 1) -
          H_ext r ((n : ℝ) + 1 + x) / ((n : ℝ) + 1 + x) := by
      intro n
      induction n with
      | zero => simp [add_comm]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    simp_rw [hpart]
    have htail :
        Filter.Tendsto
          (fun n : ℕ => H_ext r ((n : ℝ) + 1 + x) / ((n : ℝ) + 1 + x))
          Filter.atTop (nhds 0) :=
      squeeze_zero
        (fun n => H_ext_div_nonneg (by positivity))
        (fun n => H_ext_div_antitone hr (by positivity) (by linarith))
        (tendsto_H_ext_div_nat hr)
    simpa using tendsto_const_nhds.sub htail
  · intro k
    have h := H_ext_div_antitone hr
      (by positivity : (0 : ℝ) < (k : ℝ) + 1 + x)
      (by push_cast; linarith : (k : ℝ) + 1 + x ≤ ((k + 1 : ℕ) : ℝ) + 1 + x)
    linarith

private lemma G_nat_succ (r n : ℕ) :
    G_nat r (n + 1) = G_nat r n + H_nat r (n + 1) / ((n : ℝ) + 1) := by
  unfold G_nat
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  push_cast
  ring

private lemma G_ext_nat {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : G_ext r (n : ℝ) = G_nat r n := by
  induction n with
  | zero =>
    simp [G_ext, G_nat]
  | succ n ih =>
    push_cast
    have h := G_ext_add_one hr (Nat.cast_nonneg (α := ℝ) n)
    have hH : H_ext r ((n : ℝ) + 1) = H_nat r (n + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using H_ext_nat hr (n + 1)
    rw [G_nat_succ, ← ih, ← hH]
    linarith

private lemma G_ext_monotoneOn {r : ℕ} (hr : 1 ≤ r) : MonotoneOn (G_ext r) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold G_ext
  refine (summable_G_ext_term hr hx).tsum_le_tsum (fun k => ?_) (summable_G_ext_term hr hy)
  have hx' : 0 ≤ x := Set.mem_Ici.mp hx
  have h := H_ext_div_antitone hr (by positivity : (0 : ℝ) < (k : ℝ) + 1 + x)
    (by linarith : (k : ℝ) + 1 + x ≤ (k : ℝ) + 1 + y)
  linarith

private lemma rec_iter {r : ℕ} {f : ℝ → ℝ}
    (hfrec : ∀ x : ℝ, 0 ≤ x → f (x + 1) - f x = H_ext r (x + 1) / (x + 1))
    {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    f (y + (N : ℝ)) - f y =
      ∑ k ∈ Finset.range N, H_ext r ((k : ℝ) + 1 + y) / ((k : ℝ) + 1 + y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep := hfrec (y + (N : ℝ)) (by positivity)
    have h1 : y + ((N + 1 : ℕ) : ℝ) = y + (N : ℝ) + 1 := by push_cast; ring
    have h2 : y + (N : ℝ) + 1 = (N : ℝ) + 1 + y := by ring
    rw [h1]
    rw [h2] at hstep ⊢
    linarith

private lemma G_ext_unique {r : ℕ} (hr : 1 ≤ r) (f : ℝ → ℝ)
    (hf0 : f 0 = 0)
    (hfrec : ∀ x : ℝ, 0 ≤ x → f (x + 1) - f x = H_ext r (x + 1) / (x + 1))
    (hfmono : MonotoneOn f (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    f x = G_ext r x := by
  let M : ℕ := Nat.ceil x
  have hxM : x ≤ (M : ℝ) := Nat.le_ceil x
  have hdiff_tendsto :
      Filter.Tendsto (fun N : ℕ => f (x + (N : ℝ)) - f (N : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero
      (fun N => ?_)
      (fun N => ?_)
      (by simpa using (tendsto_H_ext_div_nat hr).const_mul (M : ℝ))
    · have hle : f (N : ℝ) ≤ f (x + (N : ℝ)) :=
        hfmono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
      linarith
    · have hle : f (x + (N : ℝ)) ≤ f ((N : ℝ) + (M : ℝ)) :=
        hfmono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
      have hiter := rec_iter hfrec (Nat.cast_nonneg (α := ℝ) N) M
      have hsum :
          ∑ k ∈ Finset.range M, H_ext r ((k : ℝ) + 1 + (N : ℝ)) / ((k : ℝ) + 1 + (N : ℝ)) ≤
            (M : ℝ) * (H_ext r ((N : ℝ) + 1) / ((N : ℝ) + 1)) := by
        calc
          ∑ k ∈ Finset.range M, H_ext r ((k : ℝ) + 1 + (N : ℝ)) / ((k : ℝ) + 1 + (N : ℝ))
              ≤ ∑ _k ∈ Finset.range M, H_ext r ((N : ℝ) + 1) / ((N : ℝ) + 1) := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact H_ext_div_antitone hr (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
          _ = (M : ℝ) * (H_ext r ((N : ℝ) + 1) / ((N : ℝ) + 1)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
          H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x)) =
      f x - (f (x + (N : ℝ)) - f (N : ℝ)) := by
    intro N
    rw [Finset.sum_sub_distrib]
    have h1 := rec_iter hfrec (le_refl 0) N
    have h2 := rec_iter hfrec hx N
    simp only [zero_add, add_zero, hf0, sub_zero] at h1
    linarith
  have ht1 :
      Filter.Tendsto
        (fun N : ℕ =>
          ∑ k ∈ Finset.range N,
            (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
              H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x)))
        Filter.atTop (nhds (G_ext r x)) :=
    (summable_G_ext_term hr hx).hasSum.tendsto_sum_nat
  have ht2 :
      Filter.Tendsto
        (fun N : ℕ =>
          ∑ k ∈ Finset.range N,
            (H_ext r ((k : ℝ) + 1) / ((k : ℝ) + 1) -
              H_ext r ((k : ℝ) + 1 + x) / ((k : ℝ) + 1 + x)))
        Filter.atTop (nhds (f x)) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hdiff_tendsto
  exact tendsto_nhds_unique ht2 ht1

private lemma G_ext_one_closed_form {x : ℝ} (hx : 0 ≤ x) :
    G_ext 1 x = ((H_ext 1 x) ^ 2 + H_ext 2 x) / 2 := by
  symm
  refine G_ext_unique (by norm_num : 1 ≤ 1)
    (fun y => ((H_ext 1 y) ^ 2 + H_ext 2 y) / 2) ?_ ?_ ?_ hx
  · simp [H_ext_zero]
  · intro y hy
    have h1 := H_ext_add_one (by norm_num : 1 ≤ 1) hy
    have h2 := H_ext_add_one (by norm_num : 1 ≤ 2) hy
    have h1' : H_ext 1 (y + 1) = H_ext 1 y + 1 / (y + 1) := by
      rw [pow_one] at h1
      linarith
    have h2' : H_ext 2 (y + 1) = H_ext 2 y + 1 / (y + 1) ^ 2 := by linarith
    have hy1 : y + 1 ≠ 0 := by positivity
    rw [h1', h2']
    field_simp
    ring
  · intro a ha b hb hab
    have h1 : H_ext 1 a ≤ H_ext 1 b := H_ext_monotoneOn (by norm_num) ha hb hab
    have h2 : H_ext 2 a ≤ H_ext 2 b := H_ext_monotoneOn (by norm_num) ha hb hab
    have hnn1 : 0 ≤ H_ext 1 a := H_ext_nonneg (Set.mem_Ici.mp ha)
    have hsq : (H_ext 1 a) ^ 2 ≤ (H_ext 1 b) ^ 2 := by nlinarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  refine ⟨fun r hr => ⟨?_, ?_, ?_, ?_, ?_⟩, fun x hx => G_ext_one_closed_form hx⟩
  · intro x hx
    exact summable_G_ext_term hr hx
  · intro n
    exact G_ext_nat hr n
  · intro x hx
    exact G_ext_add_one hr hx
  · exact G_ext_monotoneOn hr
  · intro f hf0 hfrec hfmono x hx
    exact G_ext_unique hr f hf0 hfrec hfmono hx
