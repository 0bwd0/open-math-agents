import OMAStatements.S_mo_458204
import Mathlib

open OMA.S_mo_458204

private lemma powerSum_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (k : ℕ) : 0 < powerSum x k := by
  unfold powerSum
  exact Finset.sum_pos (fun i _ => pow_pos (hx i) k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma powerSum_zero {n : ℕ} (x : Fin n → ℝ) : powerSum x 0 = (n : ℝ) := by
  simp [powerSum]

private lemma lowerBound_eq_div {n : ℕ} (x : Fin n → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    lowerBound n (powerSum x) m = powerSum x m / powerSum x (m - 1) := by
  unfold lowerBound
  split_ifs with h
  · have hm1 : m = 1 := by omega
    subst hm1
    simp [powerSum_zero]
  · rfl

private lemma M_pos {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  have h0 : x ⟨0, hn⟩ ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x :=
    Finset.le_sup' x (Finset.mem_univ ⟨0, hn⟩)
  linarith [hx ⟨0, hn⟩]

private lemma lowerBound_le_M {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℕ} (hm : 1 ≤ m) :
    lowerBound n (powerSum x) m ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  rw [lowerBound_eq_div x hm]
  rw [div_le_iff₀ (powerSum_pos hn hx (m - 1))]
  have hm_eq : m = (m - 1) + 1 := by omega
  calc
    powerSum x m = ∑ i : Fin n, x i ^ ((m - 1) + 1) := by rw [← hm_eq]; rfl
    _ = ∑ i : Fin n, x i ^ (m - 1) * x i := by simp [pow_succ]
    _ ≤ ∑ i : Fin n, x i ^ (m - 1) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ i))
        (pow_nonneg (hx i).le _)
    _ = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x * powerSum x (m - 1) := by
      rw [← Finset.sum_mul, mul_comm]
      rfl

private lemma pow_rpow_inv_nat {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    (y ^ m) ^ (1 / (m : ℝ)) = y := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast y m, ← Real.rpow_mul hy, mul_one_div_cancel hm0, Real.rpow_one]

private lemma rpow_inv_nat_pow {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    (y ^ (1 / (m : ℝ))) ^ m = y := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast (y ^ (1 / (m : ℝ))) m, ← Real.rpow_mul hy, one_div_mul_cancel hm0,
    Real.rpow_one]

private lemma le_upperBound_of_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    x i ≤ upperBound (powerSum x) m := by
  have hpow : x i ^ m ≤ powerSum x m := by
    unfold powerSum
    exact Finset.single_le_sum (fun j _ => pow_nonneg (hx j).le m) (Finset.mem_univ i)
  have hm_pos : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  calc
    x i = (x i ^ m) ^ (1 / (m : ℝ)) := (pow_rpow_inv_nat (hx i).le hm).symm
    _ ≤ (powerSum x m) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (pow_nonneg (hx i).le m) hpow hm_pos

private lemma M_le_upperBound {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℕ} (hm : 1 ≤ m) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤ upperBound (powerSum x) m :=
  Finset.sup'_le _ _ (fun i _ => le_upperBound_of_le hx hm i)

private lemma lowerBound_step {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℕ} (hm : 1 ≤ m) :
    lowerBound n (powerSum x) m ≤ lowerBound n (powerSum x) (m + 1) := by
  rw [lowerBound_eq_div x hm, lowerBound_eq_div x (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [div_le_div_iff₀ (powerSum_pos hn hx (m - 1)) (powerSum_pos hn hx m)]
  unfold powerSum
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => x i ^ m)
    (f := fun i => x i ^ (m + 1))
    (g := fun i => x i ^ (m - 1))
    (fun i _ => pow_nonneg (hx i).le _)
    (fun i _ => pow_nonneg (hx i).le _)
    (fun i _ => le_of_eq (by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega))
  simpa [sq] using hcs

private lemma upperBound_step {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m : ℕ} (hm : 1 ≤ m) :
    upperBound (powerSum x) (m + 1) ≤ upperBound (powerSum x) m := by
  set U := upperBound (powerSum x) m
  have hU_nonneg : 0 ≤ U := Real.rpow_nonneg (powerSum_pos hn hx m).le _
  have hU_pow : U ^ m = powerSum x m := rpow_inv_nat_pow (powerSum_pos hn hx m).le hm
  have hsum : powerSum x (m + 1) ≤ U ^ (m + 1) := by
    calc
      powerSum x (m + 1) = ∑ i : Fin n, x i ^ m * x i := by simp [powerSum, pow_succ]
      _ ≤ ∑ i : Fin n, x i ^ m * U := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (le_upperBound_of_le hx hm i)
          (pow_nonneg (hx i).le m)
      _ = powerSum x m * U := by rw [← Finset.sum_mul]; rfl
      _ = U ^ (m + 1) := by rw [← hU_pow, pow_succ]
  have hm1_pos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  calc
    upperBound (powerSum x) (m + 1) = (powerSum x (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := rfl
    _ ≤ (U ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (powerSum_pos hn hx (m + 1)).le hsum hm1_pos
    _ = U := pow_rpow_inv_nat hU_nonneg (by omega)

private lemma lowerBound_mono {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂) :
    lowerBound n (powerSum x) m₁ ≤ lowerBound n (powerSum x) m₂ := by
  induction h with
  | refl => exact le_rfl
  | @step k hk ih => exact ih.trans (lowerBound_step hn hx (le_trans hm₁ hk))

private lemma upperBound_anti {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂) :
    upperBound (powerSum x) m₂ ≤ upperBound (powerSum x) m₁ := by
  induction h with
  | refl => exact le_rfl
  | @step k hk ih => exact (upperBound_step hn hx (le_trans hm₁ hk)).trans ih

private lemma powerSum_div_n_le_lowerBound_pow {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {m : ℕ} (hm : 1 ≤ m) :
    powerSum x m / (n : ℝ) ≤ (lowerBound n (powerSum x) m) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [lowerBound]
  | succ k hk ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hL_nonneg : 0 ≤ lowerBound n (powerSum x) (k + 1) := by
      rw [lowerBound_eq_div x hk1]
      exact div_nonneg (powerSum_pos hn hx (k + 1)).le (powerSum_pos hn hx k).le
    have hstep : lowerBound n (powerSum x) k ≤ lowerBound n (powerSum x) (k + 1) :=
      lowerBound_step hn hx hk
    have hLk_nonneg : 0 ≤ lowerBound n (powerSum x) k := by
      rw [lowerBound_eq_div x hk]
      exact div_nonneg (powerSum_pos hn hx k).le (powerSum_pos hn hx (k - 1)).le
    have hpow_le : (lowerBound n (powerSum x) k) ^ k ≤ (lowerBound n (powerSum x) (k + 1)) ^ k :=
      pow_le_pow_left₀ hLk_nonneg hstep k
    have hdiv : powerSum x (k + 1) / (n : ℝ) =
        (powerSum x k / (n : ℝ)) * (powerSum x (k + 1) / powerSum x k) := by
      have hpk : powerSum x k ≠ 0 := (powerSum_pos hn hx k).ne'
      field_simp
    have hLb : lowerBound n (powerSum x) (k + 1) = powerSum x (k + 1) / powerSum x k := by
      simpa using lowerBound_eq_div x hk1
    rw [hdiv, ← hLb, pow_succ]
    exact mul_le_mul (ih.trans hpow_le) le_rfl hL_nonneg (pow_nonneg hL_nonneg k)

private lemma tendsto_nat_rpow_one_div {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun m : ℕ => (n : ℝ) ^ (1 / (m : ℝ))) Filter.atTop (nhds 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [Real.rpow_zero] using
    (tendsto_const_nhds (x := (n : ℝ))).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hn0)

private lemma tendsto_nat_rpow_neg_one_div {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun m : ℕ => (n : ℝ) ^ (-(1 / (m : ℝ)))) Filter.atTop (nhds 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [Real.rpow_zero] using
    (tendsto_const_nhds (x := (n : ℝ))).rpow tendsto_one_div_atTop_nhds_zero_nat.neg (Or.inl hn0)

theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx a M
  refine ⟨fun m hm => ⟨lowerBound_le_M hn hx hm, M_le_upperBound hn hx hm⟩, ?_, ?_⟩
  · intro m₁ m₂ hm₁ h12
    exact ⟨lowerBound_mono hn hx hm₁ h12, upperBound_anti hn hx hm₁ h12⟩
  · have hM_pos : 0 < M := M_pos hn hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · -- lowerBound → M
      have h_upper : ∀ᶠ m in Filter.atTop, lowerBound n a m ≤ M := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact lowerBound_le_M hn hx hm
      have h_lower : ∀ᶠ (m : ℕ) in Filter.atTop,
          M * (n : ℝ) ^ (-(1 / (m : ℝ))) ≤ lowerBound n a m := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hM_pow : M ^ m ≤ a m := by
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
          have hMi : M = x i₀ := hi₀
          rw [hMi]
          exact Finset.single_le_sum (fun j _ => pow_nonneg (hx j).le m) (Finset.mem_univ i₀)
        have h1 : M ^ m / (n : ℝ) ≤ (lowerBound n a m) ^ m :=
          (div_le_div_of_nonneg_right hM_pow hn_pos.le).trans
            (powerSum_div_n_le_lowerBound_pow hn hx hm)
        have hL_nonneg : 0 ≤ lowerBound n a m := by
          rw [show a = powerSum x from rfl, lowerBound_eq_div x hm]
          exact div_nonneg (powerSum_pos hn hx m).le (powerSum_pos hn hx (m - 1)).le
        have hm_pos : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        have h2 := Real.rpow_le_rpow (div_nonneg (pow_nonneg hM_pos.le m) hn_pos.le) h1 hm_pos
        rw [pow_rpow_inv_nat hL_nonneg hm] at h2
        have h3 : (M ^ m / (n : ℝ)) ^ (1 / (m : ℝ)) = M * (n : ℝ) ^ (-(1 / (m : ℝ))) := by
          rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg hM_pos.le m) (inv_nonneg.mpr hn_pos.le),
            pow_rpow_inv_nat hM_pos.le hm, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
        rwa [h3] at h2
      have h_lim : Filter.Tendsto (fun m : ℕ => M * (n : ℝ) ^ (-(1 / (m : ℝ))))
          Filter.atTop (nhds M) := by
        simpa using tendsto_const_nhds.mul (tendsto_nat_rpow_neg_one_div hn)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim tendsto_const_nhds h_lower h_upper
    · -- upperBound → M
      have h_lower : ∀ᶠ m in Filter.atTop, M ≤ upperBound a m := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact M_le_upperBound hn hx hm
      have h_upper : ∀ᶠ m in Filter.atTop, upperBound a m ≤ (n : ℝ) ^ (1 / (m : ℝ)) * M := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hsum : a m ≤ (n : ℝ) * M ^ m := by
          calc
            a m = ∑ i : Fin n, x i ^ m := rfl
            _ ≤ ∑ _i : Fin n, M ^ m := by
              apply Finset.sum_le_sum
              intro i _
              exact pow_le_pow_left₀ (hx i).le (Finset.le_sup' x (Finset.mem_univ i)) m
            _ = (n : ℝ) * M ^ m := by simp
        have hm_pos : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        calc
          upperBound a m = (a m) ^ (1 / (m : ℝ)) := rfl
          _ ≤ ((n : ℝ) * M ^ m) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow (powerSum_pos hn hx m).le hsum hm_pos
          _ = (n : ℝ) ^ (1 / (m : ℝ)) * M := by
            rw [Real.mul_rpow hn_pos.le (pow_nonneg hM_pos.le m), pow_rpow_inv_nat hM_pos.le hm]
      have h_lim : Filter.Tendsto (fun m : ℕ => (n : ℝ) ^ (1 / (m : ℝ)) * M)
          Filter.atTop (nhds M) := by
        simpa using (tendsto_nat_rpow_one_div hn).mul tendsto_const_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lower h_upper
