import OMAStatements.S_mo_259331
import Mathlib
open OMA.S_mo_259331

private lemma probs {n : ℕ} {c : ℝ} (hnp : (0:ℝ) < n) (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) (hk : k ≤ n) : 0 ≤ up n c k ∧ up n c k ≤ 1 ∧ 0 ≤ down n c k ∧ 0 ≤ 1-up n c k-down n c k := by
  have hkn : (k:ℝ) / n ≤ 1 := (div_le_one hnp).2 (by exact_mod_cast hk)
  have h0 : 0 ≤ (k:ℝ)/n := by positivity
  unfold up down
  rw [mul_div_assoc]
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_, by positivity, ?_⟩
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hc1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hkn) hc.le, mul_nonneg h0 (sub_nonneg.mpr hc1)]

private lemma drift {n : ℕ} {c r : ℝ} (hnp : (0:ℝ) < n) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hr1 : r < 1) (heq : 2*r = c/n) (k : ℕ) (hk : k ≤ n) : step n c (potential r) k ≤ (1-(1-r)*r^(n+1)) * potential r k := by
  cases k with
  | zero => simp [step, potential]
  | succ j =>
    let u := up n c (j+1)
    let d := down n c (j+1)
    have hu := (probs hnp hc hc1 (j+1) hk).2.1
    have hd : 2*r ≤ d := by
      rw [heq]; dsimp [d, down]; apply div_le_div_of_nonneg_right _ hnp.le
      push_cast; nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) j)]
    have hdiff : r ≤ d-u*r := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_right hu hr.le]
    have negdrift : (1-r)*r^(n+1) ≤ r^j*(1-r)*(d-u*r) := by
      have b : r^n ≤ r^j := pow_le_pow_of_le_one hr.le hr1.le (by omega)
      rw [pow_succ]; calc
        _ ≤ (1-r)*(r^j*r) := by gcongr
        _ = r^j*(1-r)*r := by ring
        _ ≤ _ := by gcongr
    have hmin : u * potential r (min (j+1+1) n) = u * potential r (j+1+1) := by
      by_cases h : j+1 < n
      · rw [min_eq_left (by omega)]
      · have e : j+1 = n := by omega
        have z : u = 0 := by dsimp [u, up]; rw [e, div_self hnp.ne']; ring
        simp [z]
    unfold step
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    change u * potential r (min (j+1+1) n) + d * potential r j + (1-u-d)*potential r (j+1) ≤ _
    rw [hmin]
    unfold potential
    simp only [pow_succ] at negdrift ⊢
    nlinarith only [negdrift, mul_nonneg (show 0 ≤ (1-r)*(r^n*r) by positivity) (show 0 ≤ r^j*r by positivity)]

private lemma tails {n : ℕ} {c r a : ℝ} (hnp : (0:ℝ) < n) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) (hD : ∀ k ≤ n, step n c (potential r) k ≤ a * potential r k) (t : ℕ) : ∀ k ≤ n, tail n c t k ≤ a^t * potential r k / (1-r) := by
  induction t with
  | zero =>
    intro k hk
    cases k with
    | zero => simp [tail, potential]
    | succ j =>
      simp only [tail, Nat.succ_ne_zero, if_false, pow_zero, one_mul, potential]
      apply (le_div_iff₀ (by linarith)).2
      have b : r^(j+1) ≤ r^1 := pow_le_pow_of_le_one hr.le hr1.le (by omega)
      simpa using (sub_le_sub_left b 1)
  | succ t ih =>
    intro k hk
    by_cases hz : k = 0
    · subst k; simp [tail, step, potential]
    let B := a^t / (1-r)
    have B0 : 0 ≤ B := by dsimp [B]; positivity
    have ih' (i : ℕ) (hi : i ≤ n) : tail n c t i ≤ B * potential r i := by simpa [B, div_mul_eq_mul_div] using ih i hi
    have h := hD k hk
    have p := probs hnp hc hc1 k hk
    simp only [step, if_neg hz] at h
    simp only [tail, step, if_neg hz]
    calc
      _ ≤ up n c k * (B*potential r (min (k+1) n)) + down n c k * (B*potential r (k-1)) + (1-up n c k-down n c k)*(B*potential r k) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih' _ (min_le_right ..)) p.1) (mul_le_mul_of_nonneg_left (ih' _ (by omega)) p.2.2.1)) (mul_le_mul_of_nonneg_left (ih' _ hk) p.2.2.2)
      _ = B * (up n c k * potential r (min (k+1) n) + down n c k * potential r (k-1) + (1-up n c k-down n c k)*potential r k) := by ring
      _ ≤ B * (a * potential r k) := mul_le_mul_of_nonneg_left h B0
      _ = _ := by dsimp [B]; rw [pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc hcn
  let r := c / (2*(n : ℝ))
  let a := 1-(1-r)*r^(n+1)
  change 0 < a ∧ a < 1 ∧ (∀ k ≤ n, step n c (potential r) k ≤ a * potential r k ∧ ∀ t, tail n c t k ≤ a^t * potential r k / (1-r))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hc1 : c ≤ 1 := by have := one_div_pos.mpr hnp; linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; apply (div_lt_one (by positivity)).2; linarith
  have heq : 2*r = c/n := by dsimp [r]; ring
  have hp : r^(n+1) ≤ 1 := pow_le_one₀ hr.le hr1.le
  have ha : 0 < a := by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hp)]
  have ha1 : a < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hr1) (pow_pos hr _))
  have hD := drift hnp hc hc1 hr hr1 heq
  exact ⟨ha, ha1, fun k hk => ⟨hD k hk, fun t => tails hnp hc hc1 hr hr1 ha hD t k hk⟩⟩
