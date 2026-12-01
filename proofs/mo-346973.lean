import OMAStatements.S_mo_346973
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_346973.main := by
  intro a b c n ha hb hc hn hab hac hbc hne
  dsimp only
  let m : ℤ := (Nat.gcd a b : ℤ)^n
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hm : 0 < m := by dsimp [m]; positivity
  have da : (Nat.gcd a b : ℤ) ∣ (a:ℤ) := by exact_mod_cast Nat.gcd_dvd_left a b
  have db : (Nat.gcd a b : ℤ) ∣ (b:ℤ) := by exact_mod_cast Nat.gcd_dvd_right a b
  obtain ⟨k,hk⟩ := dvd_add (pow_dvd_pow_of_dvd da n) (pow_dvd_pow_of_dvd db n)
  change (a:ℤ)^n + (b:ℤ)^n = m*k at hk
  have hn' : (a:ℤ)^n + (b:ℤ)^n ≠ (c:ℤ)^n := by exact_mod_cast hne
  let r := (c:ℤ)^n % m
  let q := (c:ℤ)^n / m
  have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hr' : r < m := Int.emod_lt_of_pos _ hm
  have hq : r + m*q = (c:ℤ)^n := Int.emod_add_mul_ediv ..
  change (if r = 0 then m else min r (m-r)) ≤ _
  rw [hk, ← hq] at hn' ⊢
  by_cases h : k ≤ q
  · have hh := mul_le_mul_of_nonneg_left h hm.le
    rw [abs_of_nonpos (by linarith)]
    split_ifs with hz
    · have hlt : k < q := by by_contra! H; have := le_antisymm h H; subst k; simp_all
      have := mul_le_mul_of_nonneg_left (show k+1 ≤ q by omega) hm.le
      linarith
    · exact (min_le_left ..).trans (by linarith)
  · have := mul_le_mul_of_nonneg_left (show q+1 ≤ k by omega) hm.le
    rw [abs_of_nonneg (by linarith)]
    split_ifs with hz
    · linarith
    · exact (min_le_right ..).trans (by linarith)
