import OMAStatements.S_mo_402233
import Mathlib
open OMA.S_mo_402233 Real Filter
private theorem fibbound (k : ℕ) : k+1 ≤ Nat.fib (k+2) := by
 induction k with
 | zero => decide
 | succ k ih =>
   have h := Nat.fib_mono (show 1 ≤ k+1 by omega)
   rw [Nat.fib_add_two (n := k+1)]
   simp at h
   change k+2 ≤ Nat.fib (k+1) + Nat.fib (k+2)
   omega
private theorem fp (k : ℕ) : 0 < fac k := by
 induction k with
 | zero => norm_num [fac]
 | succ k ih => exact mul_pos ih (by exact_mod_cast (show 0 < Nat.fib (k+2) by have := fibbound k; omega))
private theorem conv (z : ℝ) : Summable (fun k : ℕ => z^k / fac k) := by
 obtain ⟨N,hN⟩ := exists_nat_gt (2*|z|)
 apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
 filter_upwards [eventually_ge_atTop N] with k hk
 have h : 2*|z| ≤ (Nat.fib (k+2) : ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ Nat.fib (k+2) by have := fibbound k; omega))
 simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (fp _), pow_succ, abs_mul]
 rw [div_le_iff₀ (fp (k+1))]
 change _ ≤ 1 / 2 * (|z| ^ k / fac k) * (fac k * _)
 field_simp [ne_of_gt (fp k)]
 nlinarith [mul_nonneg (pow_nonneg (abs_nonneg z) k) (sub_nonneg.mpr h)]
private theorem tailE (z : ℝ) : (∑' k : ℕ, z^(k+1)/fac (k+1)) = E z - 1 := by
 have h := (conv z).tsum_eq_zero_add
 change E z = z^0/(1:ℝ) + ∑' k : ℕ, z^(k+1)/fac (k+1) at h
 rw [pow_zero,div_one] at h
 linarith

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
 refine ⟨conv, ?_⟩
 intro x
 dsimp only
 let p := goldenRatio
 let q := goldenConj
 let t := p^x / p
 have hp : 0 < p := by dsimp [p,goldenRatio]; positivity
 have pt : p*t = p^x := by dsimp [t]; field_simp [hp.ne']
 have ident (k : ℕ) : p * ((p*t)^(k+1)/fac (k+1)) - q * ((q*t)^(k+1)/fac (k+1)) = (√5*t) * (t^k/fac k) := by
   have h := Real.coe_fib_eq (k+2)
   have hb : p^(k+2)-q^(k+2) = √5 * (Nat.fib (k+2) : ℝ) := by dsimp [p,q]; field_simp at h; linarith
   have hf : (Nat.fib (k+2) : ℝ) ≠ 0 := by exact_mod_cast (show Nat.fib (k+2) ≠ 0 by have := fibbound k; omega)
   rw [fac, mul_pow, mul_pow]
   field_simp [ne_of_gt (fp k),hf]
   simp only [pow_succ] at hb ⊢
   linear_combination (norm := ring_nf) t^k*t * hb
 have hs (z : ℝ) := (summable_nat_add_iff 1).mpr (conv z)
 have H : (∑' k : ℕ, (p * ((p*t)^(k+1)/fac (k+1)) - q * ((q*t)^(k+1)/fac (k+1)))) = ∑' k : ℕ, (√5*t) * (t^k/fac k) := tsum_congr ident
 rw [((hs (p*t)).mul_left p).tsum_sub ((hs (q*t)).mul_left q), (hs _).tsum_mul_left, (hs _).tsum_mul_left, (conv t).tsum_mul_left, tailE, tailE] at H
 change p*(E (p*t)-1)-q*(E (q*t)-1) = _ * E t at H
 have he : (∑' k : ℕ, p^(x*k)/fac k) = E (p*t) := by
   apply tsum_congr; intro k; rw [pt, Real.rpow_mul hp.le,Real.rpow_natCast]
 change (∑' k : ℕ, p^(x*k)/fac k) = 1 + (√5*t*E t + q*(E (q*t)-1))/p
 rw [he]
 have H2 : p * E (p*t) = p + √5*t*E t + q*(E (q*t)-1) := by linarith [H]
 calc
  E (p*t) = (p * E (p*t)) / p := by field_simp [hp.ne']
  _ = (p + √5*t*E t + q*(E (q*t)-1)) / p := by rw [H2]
  _ = 1 + (√5*t*E t + q*(E (q*t)-1))/p := by rw [add_assoc,add_div,div_self hp.ne']
