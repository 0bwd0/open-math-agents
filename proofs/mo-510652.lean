import OMAStatements.S_mo_510652

namespace OMA.X_mo_510652

open Nat Finset Complex

private theorem distinct_mul_dvd_factorial {a b n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ n) (hb' : b ≤ n) (hab : a ≠ b) :
    a*b ∣ n.factorial := by
  rcases lt_or_gt_of_ne hab with h | h
  · calc
      a*b ∣ (b-1).factorial * b :=
        Nat.mul_dvd_mul_right (Nat.dvd_factorial ha (by omega)) b
      _ = b.factorial := by
        cases b with
        | zero => omega
        | succ b => rw [Nat.factorial_succ, Nat.add_one_sub_one, mul_comm]
      _ ∣ n.factorial := Nat.factorial_dvd_factorial hb'
  · rw [mul_comm]
    calc
      b*a ∣ (a-1).factorial * a :=
        Nat.mul_dvd_mul_right (Nat.dvd_factorial hb (by omega)) a
      _ = a.factorial := by
        cases a with
        | zero => omega
        | succ a => rw [Nat.factorial_succ, Nat.add_one_sub_one, mul_comm]
      _ ∣ n.factorial := Nat.factorial_dvd_factorial ha'

private theorem composite_dvd {k : ℕ} (hk : 5 ≤ k) (hn : ¬ k.Prime) :
    k ∣ (k-1).factorial := by
  obtain ⟨a, had, ha, hak⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 1 < k) hn
  obtain ⟨b, heq⟩ := had
  have hb : 1 < b := by
    by_contra! hb
    interval_cases b <;> simp_all
  by_cases hab : a = b
  · subst b
    have h3 : 3 ≤ a := by
      by_contra! h3
      have : a = 2 := by omega
      simp_all
    have hm : 2*a < k := by rw [heq]; nlinarith
    refine (show k ∣ a*(2*a) from ⟨2, by rw [heq]; ring⟩).trans ?_
    exact distinct_mul_dvd_factorial (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hbk : b < k := by rw [heq]; nlinarith
    rw [heq]
    exact distinct_mul_dvd_factorial (by omega) (by omega) (by omega) (by omega) hab

private theorem summand (k : ℕ) (hk : 5 ≤ k) :
    (exp (2 * Real.pi * I * ((k-1).factorial : ℂ) / k) - 1) /
      (exp (-2 * Real.pi * I / k) - 1) = if k.Prime then 1 else 0 := by
  let c : ℂ := 2 * Real.pi * I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hneg : -2 * (Real.pi : ℂ) * I / k = -c / k := by simp [c]
  rw [hneg]
  have hden : exp (-c / k) - 1 ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := exp_eq_one_iff.mp (sub_eq_zero.mp he)
    have heq : (z : ℂ) * (k : ℂ) = -1 := by
      have hy := (div_eq_iff hk0).mp hz
      apply mul_right_cancel₀ hc
      rw [← neg_eq_neg_one_mul, hy]
      change _ = (z : ℂ) * c * (k : ℂ)
      ring
    have heq' : z * (k : ℤ) = -1 := by exact_mod_cast heq
    have hd : (k : ℤ) ∣ 1 := dvd_neg.mp ⟨z, by simpa [mul_comm] using heq'.symm⟩
    have hk1 : (k : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd
    omega
  change (exp (c * ((k-1).factorial : ℂ) / k) - 1) / _ = _
  split_ifs with hp
  · haveI : Fact k.Prime := ⟨hp⟩
    have hdiv : k ∣ (k-1).factorial + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma, neg_add_cancel]
    obtain ⟨q, hq⟩ := hdiv
    have hq' : ((k-1).factorial : ℂ) + 1 = (k : ℂ) * (q : ℂ) := by exact_mod_cast hq
    have heq : c * ((k-1).factorial : ℂ) / k = -c / k + (q : ℂ) * c := by
      apply (div_eq_iff hk0).2
      rw [add_mul, div_mul_cancel₀ _ hk0]
      linear_combination c * hq'
    rw [heq, exp_add, show exp ((q : ℂ) * c) = 1 from exp_nat_mul_two_pi_mul_I q,
      mul_one, div_self hden]
  · obtain ⟨q, hq⟩ := composite_dvd hk hp
    have hq' : ((k-1).factorial : ℂ) = (k : ℂ) * (q : ℂ) := by exact_mod_cast hq
    have heq : c * ((k-1).factorial : ℂ) / k = (q : ℂ) * c := by
      rw [hq']
      field_simp
    rw [heq, show exp ((q : ℂ) * c) = 1 from exp_nat_mul_two_pi_mul_I q, sub_self, zero_div]

end OMA.X_mo_510652

open Nat Finset
open OMA.X_mo_510652

theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  intro n hn
  simp_rw [← Nat.primesLE_card_eq_primeCounting]
  have hterm : ∀ k ∈ Icc 5 n,
      (Complex.exp (2 * Real.pi * Complex.I * ((k-1).factorial : ℂ) / k) - 1) /
        (Complex.exp (-2 * Real.pi * Complex.I / k) - 1) = if k.Prime then 1 else 0 :=
    fun k hk => summand k (mem_Icc.mp hk).1
  rw [sum_congr rfl hterm]
  have hcount (n : ℕ) (hn : 5 ≤ n) :
      ((primesLE n).card : ℂ) = 2 + ∑ k ∈ Icc 5 n, if k.Prime then 1 else 0 := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [show Icc 5 5 = {5} by simp, sum_singleton]
      norm_num [show (primesLE 5).card = 3 by decide, show Nat.Prime 5 by decide]
    | succ n hn ih =>
      have hI : Icc 5 (n+1) = insert (n+1) (Icc 5 n) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      rw [hI, sum_insert (by simp), primesLE_succ]
      split_ifs with hp
      · rw [card_insert_of_notMem (Nat.notMem_primesLE n), Nat.cast_add, Nat.cast_one, ih]
        ring
      · rw [ih, zero_add]
  exact hcount n (by omega)
