import OMAStatements.S_mo_119182
import Mathlib

open OMA.S_mo_119182

private noncomputable def aSeq (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => 1 + ((p + 1 : ℕ) : ℝ) / (n : ℝ) * aSeq n p

private noncomputable def sSeq (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | p + 1 => aSeq n p + (p : ℝ) / (n : ℝ) * sSeq n p

private noncomputable def fallTerm (n p : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (((p : ℝ) - (k : ℝ)) / (n : ℝ)) * fallTerm n p k

private lemma fallTerm_succ_succ (n p k : ℕ) :
    fallTerm n (p + 1) (k + 1) = (((p + 1 : ℕ) : ℝ) / (n : ℝ)) * fallTerm n p k := by
  induction k with
  | zero =>
    simp [fallTerm]
  | succ k ih =>
    rw [fallTerm, ih, fallTerm]
    push_cast
    ring

private lemma aSeq_eq_sum (n p : ℕ) :
    aSeq n p = ∑ k ∈ Finset.range (p + 1), fallTerm n p k := by
  induction p with
  | zero =>
    simp [aSeq, fallTerm]
  | succ p ih =>
    rw [Finset.sum_range_succ']
    simp only [fallTerm_succ_succ, ← Finset.mul_sum, ← ih, aSeq]
    rw [fallTerm]
    ring

private lemma sSeq_eq_sum (n p : ℕ) :
    sSeq n (p + 1) = ∑ k ∈ Finset.range (p + 1), ((k + 1 : ℕ) : ℝ) * fallTerm n p k := by
  induction p with
  | zero =>
    simp [sSeq, aSeq, fallTerm]
  | succ p ih =>
    have hsplit :
        ∑ k ∈ Finset.range (p + 2), ((k + 1 : ℕ) : ℝ) * fallTerm n (p + 1) k =
        (∑ k ∈ Finset.range (p + 2), fallTerm n (p + 1) k) +
        (∑ k ∈ Finset.range (p + 2), (k : ℝ) * fallTerm n (p + 1) k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hsplit, ← aSeq_eq_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, fallTerm_succ_succ]
    have hmul :
        ∑ x ∈ Finset.range (p + 1), ((x + 1 : ℕ) : ℝ) * ((((p + 1 : ℕ) : ℝ) / (n : ℝ)) * fallTerm n p x) =
        (((p + 1 : ℕ) : ℝ) / (n : ℝ)) * ∑ x ∈ Finset.range (p + 1), ((x + 1 : ℕ) : ℝ) * fallTerm n p x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hmul, ← ih, sSeq]

private lemma fallTerm_self_succ (n p : ℕ) : fallTerm n p (p + 1) = 0 := by
  simp [fallTerm]

private lemma sum_range_sub_telescope (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma aSeq_add_sSeq_eq (n : ℕ) (hn : 2 ≤ n) :
    aSeq n (n - 2) + sSeq n (n - 1) = (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  rw [hn1, aSeq_eq_sum, sSeq_eq_sum, ← Finset.sum_add_distrib]
  have hterm :
      ∑ k ∈ Finset.range (n - 2 + 1),
        (fallTerm n (n - 2) k + ((k + 1 : ℕ) : ℝ) * fallTerm n (n - 2) k) =
      (n : ℝ) * ∑ k ∈ Finset.range (n - 2 + 1),
        (fallTerm n (n - 2) k - fallTerm n (n - 2) (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [fallTerm]
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]
      norm_num
    rw [hcast]
    push_cast
    field_simp [hn0]
    ring
  rw [hterm, sum_range_sub_telescope, fallTerm, fallTerm_self_succ]
  ring

private lemma fallTerm_nonneg (n p k : ℕ) (hk : k ≤ p) : 0 ≤ fallTerm n p k := by
  induction k with
  | zero => simp [fallTerm]
  | succ k ih =>
    simp only [fallTerm]
    have hle : (k : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (by omega)
    have h1 : 0 ≤ ((p : ℝ) - (k : ℝ)) / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg n)
    exact mul_nonneg h1 (ih (by omega))

private lemma fallTerm_le_one (n p k : ℕ) (hpn : p ≤ n) (hk : k ≤ p) :
    fallTerm n p k ≤ 1 := by
  induction k with
  | zero => simp [fallTerm]
  | succ k ih =>
    simp only [fallTerm]
    have hle : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpn
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h0 : 0 ≤ fallTerm n p k := fallTerm_nonneg n p k (by omega)
    have h1 : ((p : ℝ) - (k : ℝ)) / (n : ℝ) ≤ 1 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [div_le_one hn_pos]
        linarith
    calc (((p : ℝ) - (k : ℝ)) / (n : ℝ)) * fallTerm n p k
        ≤ 1 * 1 := mul_le_mul h1 (ih (by omega)) h0 zero_le_one
      _ = 1 := one_mul 1

private lemma sSeq_pos (n : ℕ) (hn : 2 ≤ n) : 0 < sSeq n (n - 1) := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  rw [hn1, sSeq_eq_sum, Finset.sum_range_succ']
  have h0 : (((0 : ℕ) + 1 : ℕ) : ℝ) * fallTerm n (n - 2) 0 = 1 := by simp [fallTerm]
  rw [h0]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (n - 2), (((k + 1 : ℕ) + 1 : ℕ) : ℝ) * fallTerm n (n - 2) (k + 1) := by
    refine Finset.sum_nonneg fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact mul_nonneg (Nat.cast_nonneg _) (fallTerm_nonneg n (n - 2) (k + 1) (by omega))
  linarith

private lemma aSeq_ge_one (n : ℕ) : 1 ≤ aSeq n (n - 2) := by
  rw [aSeq_eq_sum, Finset.sum_range_succ']
  have h0 : fallTerm n (n - 2) 0 = 1 := rfl
  rw [h0]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (n - 2), fallTerm n (n - 2) (k + 1) := by
    refine Finset.sum_nonneg fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact fallTerm_nonneg n (n - 2) (k + 1) (by omega)
  linarith

private lemma solution_N_eq (n : ℕ) (hn : 2 ≤ n) (M N : ℕ → ℝ) (h : IsSolution n M N) :
    ∀ p : ℕ, p ≤ n - 2 →
      M (n - 1) - N p = (M (n - 1) / (n : ℝ) - 1) * aSeq n p := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rcases h with ⟨hN0, _, hNp, _⟩
  intro p hp
  induction p with
  | zero =>
    rw [hN0, aSeq]
    field_simp [hn0]
    ring
  | succ p ih =>
    have hstep := hNp (p + 1) (by omega) hp
    simp only [Nat.add_sub_cancel] at hstep
    rw [hstep, aSeq]
    have ih' := ih (by omega)
    have hNp_eq : N p = M (n - 1) - (M (n - 1) / (n : ℝ) - 1) * aSeq n p := by linarith
    rw [hNp_eq]
    push_cast
    field_simp [hn0]
    ring

private lemma solution_M_eq (n : ℕ) (hn : 2 ≤ n) (M N : ℕ → ℝ) (h : IsSolution n M N) :
    ∀ p : ℕ, 1 ≤ p → p ≤ n - 1 →
      M (n - 1) - M p =
        (2 * (M (n - 1) / (n : ℝ) - 1) / (n : ℝ)) * sSeq n p - aSeq n (p - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hN := solution_N_eq n hn M N h
  rcases h with ⟨_, hM1, _, hMp⟩
  intro p hp1 hp2
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      have hN0 := hN 0 (by omega)
      have hN0' : N 0 = M (n - 1) - (M (n - 1) / (n : ℝ) - 1) * aSeq n 0 := by linarith
      rw [hM1, hN0']
      simp only [Nat.sub_self, sSeq, aSeq]
      field_simp [hn0]
      ring
    | succ q =>
      have hstep := hMp (q + 1 + 1) (by omega) hp2
      simp only [Nat.add_sub_cancel] at hstep
      have hNq := hN (q + 1) (by omega)
      have hNq' : N (q + 1) = M (n - 1) - (M (n - 1) / (n : ℝ) - 1) * aSeq n (q + 1) := by linarith
      have ih' := ih (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at ih'
      have hMq' :
          M (q + 1) = M (n - 1) -
            ((2 * (M (n - 1) / (n : ℝ) - 1) / (n : ℝ)) * sSeq n (q + 1) - aSeq n q) := by
        linarith
      rw [hstep, hNq', hMq']
      simp only [Nat.add_sub_cancel, sSeq, aSeq]
      push_cast
      field_simp [hn0]
      ring

private lemma solution_M_last_eq (n : ℕ) (hn : 2 ≤ n) (M N : ℕ → ℝ) (h : IsSolution n M N) :
    M (n - 1) = (n : ℝ) + (n : ℝ) ^ 2 * aSeq n (n - 2) / (2 * sSeq n (n - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hs0 : sSeq n (n - 1) ≠ 0 := ne_of_gt (sSeq_pos n hn)
  have hM := solution_M_eq n hn M N h (n - 1) (by omega) le_rfl
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub, sub_self] at hM
  have hkey : (2 * (M (n - 1) / (n : ℝ) - 1) / (n : ℝ)) * sSeq n (n - 1) = aSeq n (n - 2) := by
    linarith
  have hkey2 : 2 * (M (n - 1) - (n : ℝ)) * sSeq n (n - 1) = (n : ℝ) ^ 2 * aSeq n (n - 2) := by
    have := congrArg (fun x => x * (n : ℝ) ^ 2) hkey
    field_simp [hn0] at this ⊢
    linarith
  field_simp [hs0]
  linarith

private lemma exists_solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ M N : ℕ → ℝ, IsSolution n M N := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hs0 : sSeq n (n - 1) ≠ 0 := ne_of_gt (sSeq_pos n hn)
  let X : ℝ := (n : ℝ) + (n : ℝ) ^ 2 * aSeq n (n - 2) / (2 * sSeq n (n - 1))
  let T : ℝ := (n : ℝ) * aSeq n (n - 2) / (2 * sSeq n (n - 1))
  let N : ℕ → ℝ := fun p => X - T * aSeq n p
  let M : ℕ → ℝ := fun p =>
    if p = 0 then 0 else X - ((2 * T / (n : ℝ)) * sSeq n p - aSeq n (p - 1))
  have hTX : X / (n : ℝ) - 1 = T := by
    dsimp only [X, T]
    field_simp [hn0, hs0]
    ring
  have hMlast : M (n - 1) = X := by
    have hne : n - 1 ≠ 0 := by omega
    have hsub : n - 1 - 1 = n - 2 := by omega
    simp only [M, hne, ↓reduceIte, hsub]
    dsimp only [T]
    field_simp [hn0, hs0]
    ring
  refine ⟨M, N, ?_, ?_, ?_, ?_⟩
  · rw [hMlast]
    dsimp only [N]
    rw [aSeq, ← hTX]
    field_simp [hn0]
    ring
  · rw [hMlast]
    simp only [M, N, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, sSeq, aSeq]
    rw [← hTX]
    field_simp [hn0]
    ring
  · intro p hp1 _
    rw [hMlast]
    cases p with
    | zero => omega
    | succ q =>
      simp only [N, Nat.add_sub_cancel, aSeq]
      rw [← hTX]
      push_cast
      field_simp [hn0]
      ring
  · intro p hp2 _
    rw [hMlast]
    cases p with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ q =>
        simp only [M, N, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sSeq, aSeq]
        rw [← hTX]
        push_cast
        field_simp [hn0]
        ring

private lemma fallTerm_tail_le (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) :
    ∀ r : ℕ, m + r ≤ n - 2 →
      fallTerm n (n - 2) (m + r) ≤ (1 - (m : ℝ) / (n : ℝ)) ^ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  intro r hr
  induction r with
  | zero =>
    simp only [add_zero, pow_zero]
    exact fallTerm_le_one n (n - 2) m (by omega) hm
  | succ r ih =>
    rw [← add_assoc, fallTerm, pow_succ']
    have hnn : 0 ≤ fallTerm n (n - 2) (m + r) := fallTerm_nonneg n (n - 2) (m + r) (by omega)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]; norm_num
    have hfac_nonneg : 0 ≤ (((n - 2 : ℕ) : ℝ) - ((m + r : ℕ) : ℝ)) / (n : ℝ) := by
      refine div_nonneg ?_ (le_of_lt hn_pos)
      rw [hcast]
      have hle : m + r ≤ n - 2 := by omega
      have hle' : ((m + r : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
      rw [hcast] at hle'
      linarith
    have hfac_le : (((n - 2 : ℕ) : ℝ) - ((m + r : ℕ) : ℝ)) / (n : ℝ) ≤ 1 - (m : ℝ) / (n : ℝ) := by
      rw [hcast]
      have h1 : (1 : ℝ) - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hq_nonneg : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := le_trans hfac_nonneg hfac_le
    exact mul_le_mul hfac_le (ih (by omega)) hnn hq_nonneg

private lemma aSeq_upper_bound (n : ℕ) (hn : 36 ≤ n) :
    aSeq n (n - 2) ≤ 3 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_ge : (6 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (6 : ℝ) = Real.sqrt 36 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let m : ℕ := Nat.sqrt n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : Real.sqrt (n : ℝ) < (m : ℝ) := by
    simpa [m] using Real.real_sqrt_lt_nat_sqrt_succ (a := n)
  have hnsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hn_pos), sq]
    exact_mod_cast Nat.sqrt_le n
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
    dsimp only [m]
    push_cast
    linarith
  have hm_le_n2 : m ≤ n - 2 := by
    dsimp only [m]
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h6 : 6 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      omega
    have h3 : Nat.sqrt n + 3 ≤ n := by nlinarith
    omega
  have hsplit_nat : n - 2 + 1 = m + (n - 1 - m) := by omega
  rw [aSeq_eq_sum, hsplit_nat, Finset.sum_range_add]
  have hsum1 : ∑ k ∈ Finset.range m, fallTerm n (n - 2) k ≤ (m : ℝ) := by
    calc ∑ k ∈ Finset.range m, fallTerm n (n - 2) k
        ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact fallTerm_le_one n (n - 2) k (by omega) (by omega)
      _ = (m : ℝ) := by simp
  have hq_ne_one : 1 - (m : ℝ) / (n : ℝ) ≠ 1 := by
    have : (0 : ℝ) < (m : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
    linarith
  have hq_nonneg : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    rw [sub_nonneg, div_le_one hn_pos]
    exact hmn
  have hsum2 : ∑ r ∈ Finset.range (n - 1 - m), fallTerm n (n - 2) (m + r) ≤ (n : ℝ) / (m : ℝ) := by
    calc ∑ r ∈ Finset.range (n - 1 - m), fallTerm n (n - 2) (m + r)
        ≤ ∑ r ∈ Finset.range (n - 1 - m), (1 - (m : ℝ) / (n : ℝ)) ^ r := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_range] at hr
          exact fallTerm_tail_le n m (by omega) hm_le_n2 r (by omega)
      _ = ((1 - (m : ℝ) / (n : ℝ)) ^ (n - 1 - m) - 1) / ((1 - (m : ℝ) / (n : ℝ)) - 1) :=
          geom_sum_eq hq_ne_one (n - 1 - m)
      _ = (1 - (1 - (m : ℝ) / (n : ℝ)) ^ (n - 1 - m)) * ((n : ℝ) / (m : ℝ)) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos]
          ring
      _ ≤ 1 * ((n : ℝ) / (m : ℝ)) := by
          have hpow : 0 ≤ (1 - (m : ℝ) / (n : ℝ)) ^ (n - 1 - m) := pow_nonneg hq_nonneg _
          have hdiv : 0 ≤ (n : ℝ) / (m : ℝ) := le_of_lt (div_pos hn_pos hm_pos)
          nlinarith
      _ = (n : ℝ) / (m : ℝ) := one_mul _
  have hdiv_le : (n : ℝ) / (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    nlinarith
  linarith

private lemma fallTerm_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∀ k : ℕ, k ≤ n - 2 →
      1 - ((k : ℝ) * ((k : ℝ) + 3)) / (2 * (n : ℝ)) ≤ fallTerm n (n - 2) k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  intro k hk
  induction k with
  | zero =>
    simp [fallTerm]
  | succ k ih =>
    simp only [fallTerm]
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]; norm_num
    rw [hcast]
    have hfac_nonneg : 0 ≤ ((n : ℝ) - 2 - (k : ℝ)) / (n : ℝ) := by
      refine div_nonneg ?_ (le_of_lt hn_pos)
      have hle : k ≤ n - 2 := by omega
      have := Nat.cast_le (α := ℝ).mpr hle
      rw [hcast] at this
      linarith
    have hmul :
        (((n : ℝ) - 2 - (k : ℝ)) / (n : ℝ)) * (1 - ((k : ℝ) * ((k : ℝ) + 3)) / (2 * (n : ℝ))) ≤
        (((n : ℝ) - 2 - (k : ℝ)) / (n : ℝ)) * fallTerm n (n - 2) k :=
      mul_le_mul_of_nonneg_left (ih (by omega)) hfac_nonneg
    refine le_trans ?_ hmul
    have hdiff :
        (((n : ℝ) - 2 - (k : ℝ)) / (n : ℝ)) * (1 - ((k : ℝ) * ((k : ℝ) + 3)) / (2 * (n : ℝ))) -
        (1 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)) / (2 * (n : ℝ))) =
        (((k : ℝ) + 2) * (k : ℝ) * ((k : ℝ) + 3)) / (2 * (n : ℝ) ^ 2) := by
      push_cast
      field_simp [ne_of_gt hn_pos]
      ring
    have hpos : 0 ≤ (((k : ℝ) + 2) * (k : ℝ) * ((k : ℝ) + 3)) / (2 * (n : ℝ) ^ 2) := by
      positivity
    linarith

private lemma aSeq_lower_bound (n : ℕ) (hn : 36 ≤ n) :
    (3 / 8 : ℝ) * Real.sqrt (n : ℝ) ≤ aSeq n (n - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_ge : (6 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (6 : ℝ) = Real.sqrt 36 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let L : ℕ := Nat.sqrt n / 2 + 1
  have hnsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hn_pos), sq]
    exact_mod_cast Nat.sqrt_le n
  have hL_le : L ≤ n - 2 + 1 := by
    have hle : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  have hL_ge : Real.sqrt (n : ℝ) / 2 ≤ (L : ℝ) := by
    have hlt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
    have h2L : Nat.sqrt n + 1 ≤ 2 * L := by
      dsimp only [L]
      omega
    have h2L' : (Nat.sqrt n : ℝ) + 1 ≤ 2 * (L : ℝ) := by exact_mod_cast h2L
    linarith
  rw [aSeq_eq_sum]
  have hsub : Finset.range L ⊆ Finset.range (n - 2 + 1) := Finset.range_mono hL_le
  have hsum_ge :
      ∑ k ∈ Finset.range L, (3 / 4 : ℝ) ≤ ∑ k ∈ Finset.range (n - 2 + 1), fallTerm n (n - 2) k := by
    calc ∑ k ∈ Finset.range L, (3 / 4 : ℝ)
        ≤ ∑ k ∈ Finset.range L, fallTerm n (n - 2) k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hk_le_nat : k ≤ Nat.sqrt n / 2 := by omega
          have hk_le : (k : ℝ) ≤ Real.sqrt (n : ℝ) / 2 := by
            have h2k : 2 * k ≤ Nat.sqrt n := by omega
            have h2k' : 2 * (k : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h2k
            linarith
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hn_pos)
          have hnum : (k : ℝ) * ((k : ℝ) + 3) ≤ (n : ℝ) / 2 := by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
          have hfrac : ((k : ℝ) * ((k : ℝ) + 3)) / (2 * (n : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hlb := fallTerm_lower_bound n (by omega) k (by omega)
          linarith
      _ ≤ ∑ k ∈ Finset.range (n - 2 + 1), fallTerm n (n - 2) k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
          rw [Finset.mem_range] at hk
          exact fallTerm_nonneg n (n - 2) k (by omega)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
  linarith

private lemma rpow_three_halves_eq (n : ℕ) :
    (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h32 : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem OMA.solution : type_of% @OMA.S_mo_119182.main := by
  refine ⟨exists_solution, 3 / 16, 4, by norm_num, by norm_num, 36, ?_⟩
  intro n hn M N hsol
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_ge : (6 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (6 : ℝ) = Real.sqrt 36 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hn_pos)
  have hM := solution_M_last_eq n (by omega) M N hsol
  have hAS := aSeq_add_sSeq_eq n (by omega)
  have hA_lo := aSeq_lower_bound n hn
  have hA_hi := aSeq_upper_bound n hn
  have hA_ge1 := aSeq_ge_one n
  have hS_pos : 0 < sSeq n (n - 1) := sSeq_pos n (by omega)
  have hS_le_n : sSeq n (n - 1) ≤ (n : ℝ) := by linarith
  have hS_ge_half : (n : ℝ) / 2 ≤ sSeq n (n - 1) := by nlinarith
  rw [hM, rpow_three_halves_eq]
  constructor
  · have hdiv_lo : (n : ℝ) * aSeq n (n - 2) / 2 ≤
        (n : ℝ) ^ 2 * aSeq n (n - 2) / (2 * sSeq n (n - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hA_nn : 0 ≤ (n : ℝ) * aSeq n (n - 2) := by nlinarith
      nlinarith
    nlinarith
  · have hdiv_hi : (n : ℝ) ^ 2 * aSeq n (n - 2) / (2 * sSeq n (n - 1)) ≤
        3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (n : ℝ) ^ 2 * aSeq n (n - 2) ≤ (n : ℝ) ^ 2 * (3 * Real.sqrt (n : ℝ)) := by
        nlinarith
      have h2 : 0 ≤ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
      nlinarith
    nlinarith
