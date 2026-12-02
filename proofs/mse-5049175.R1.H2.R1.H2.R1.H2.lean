import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Padics.Complex

-- Credit: @thesky1231
/-!
# Finite exceptional partners for each fixed Faulhaber polynomial

Starting from the normalized Bernoulli numbers, the Taylor convolution with the
exponential series yields the classical fixed-argument asymptotics of Bernoulli
polynomials (K. Dilcher, J. Approx. Theory 49 (1987), 321–330). We use it to
exclude every fixed non-half-integer point from sufficiently high power sums.
The integer and half-integer cases are handled by the exact unit-step recurrence.

For exponent six a 3-adic comparison of Bernoulli differences proves the quartic
cofactor coprime to every other power sum of exponent greater than one.
For exponent seven the nonstandard factor is a quartic irreducible modulo five.
Its complex roots have nonzero imaginary part of absolute value at least 1/8.
The explicit Fourier remainder excludes every partner of degree at least 90.
Kernel-checked finite differences at integers handle the smaller degrees.

A fixed first polynomial has finitely many roots. Root multiplicities at zero,
minus one and minus one half then recover the stated gcd bound over the rationals.
-/

open Filter Finset Polynomial Complex OMA.S_mse_5049175
open scoped Topology Real

namespace FaulhaberAsymptotics
noncomputable section

private def tau : ℂ := 2 * (Real.pi : ℂ) * I
private def zetaNat (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^k
private def scaledNumber (k : ℕ) : ℂ := tau^k / k.factorial * (bernoulliFun k 0 : ℝ)
private def remainderTerm (k : ℕ) : ℂ := scaledNumber k + (1 + (-1)^k)

/-- Only the n=1 term survives in the limit of the positive zeta sum. -/
private theorem zeta_limit : Tendsto zetaNat atTop (𝓝 1) := by
  let g : ℕ → ℝ := fun j => if j = 1 then 1 else 0
  have hg : (∑' j, g j) = 1 := (hasSum_ite_eq (1:ℕ) (1:ℝ)).tsum_eq
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence hasSum_zeta_two.summable
  · intro j
    obtain rfl | hj := eq_or_ne j 0
    · have hzero : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (g 0)) := by simp [g]
      apply hzero.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      simp [show k≠0 by omega]
    obtain rfl | hj1 := eq_or_ne j 1
    · simp [g]
    have hlt : 1 < (j:ℝ) := by exact_mod_cast (show 1<j by omega)
    simpa [g, hj1, one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (j:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hlt)
  · filter_upwards [eventually_ge_atTop 2] with k hk j
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hj : j=0
    · simp [hj,show k≠0 by omega]
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hj1 hk)

private theorem scaled_eq (k : ℕ) (hk : 2 ≤ k) :
    scaledNumber k = -(zetaNat k : ℂ) * (1 + (-1)^k) := by
  have hs := hasSum_one_div_nat_pow_mul_fourier hk (x := 0) (by simp)
  have hr : Summable (fun n : ℕ => 1/(n:ℝ)^k) := by
    apply hasSum_zeta_two.summable.of_nonneg_of_le (fun n => by positivity)
    intro j
    by_cases hj : j=0
    · simp [hj,show k≠0 by omega]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1≤j by omega) : (1:ℝ) ≤ j) hk)
  have hc := Complex.hasSum_ofReal.mpr hr.hasSum
  have hmul := hc.mul_right ((1:ℂ)+(-1)^k)
  have eq := hs.unique (by simpa using hmul)
  dsimp [scaledNumber, tau, zetaNat]
  simp only [one_div]
  linear_combination -eq

private theorem remainder_limit : Tendsto remainderTerm atTop (𝓝 0) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp zeta_limit
  have hx : Tendsto (fun k => 1 - (zetaNat k : ℂ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:= (1:ℂ))).sub h
  have hB : ∀ k : ℕ, ‖(1 : ℂ)+(-1)^k‖ ≤ 2 := fun k => by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ)^k‖ := norm_add_le _ _
      _ = _ := by simp; norm_num
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (by simpa using hx.norm.mul_const 2)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have eq : remainderTerm k = (1-(zetaNat k:ℂ)) * (1+(-1)^k) := by rw [remainderTerm,scaled_eq k hk]; ring
  rw [eq,norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)


private def expTerm (z : ℂ) (j : ℕ) : ℂ := z^j / j.factorial

private def scaledPoly (k : ℕ) (z : ℂ) : ℂ :=
  tau^k / k.factorial * ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z

/-- Taylor coefficients split into a Bernoulli number and an exponential term. -/
private theorem convolution_formula (n : ℕ) (z : ℂ) :
    scaledPoly n z = ∑ j ∈ range (n+1), scaledNumber (n-j) * expTerm (tau*z) j := by
  simp only [scaledPoly, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_mul, map_natCast, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjn := mem_range_succ_iff.mp hj
  have he : (n.choose j : ℂ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [scaledNumber, bernoulliFun_eval_zero, expTerm, mul_pow]
  have hpow : tau^n = tau^(n-j) * tau^j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [hpow]
  push_cast
  have hn0 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hj0 : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hr0 : ((n-j).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  simp only [eq_ratCast]
  field_simp [hn0, hj0, hr0]
  linear_combination he * (tau^(n-j)*tau^j*z^j*(_root_.bernoulli (n-j):ℂ))

private theorem vanishing_convolution (u b : ℕ → ℂ) (hu : Tendsto u atTop (𝓝 0))
    (hb : Summable (fun j => ‖b j‖)) :
    Tendsto (fun n => ∑ j ∈ range (n+1), u (n-j)*b j) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hu.norm.bddAbove_range
  have hd : ∀ n, ‖u n‖ ≤ M := fun n => hM (Set.mem_range_self n)
  let row (n j : ℕ) : ℂ := if j ≤ n then u (n-j)*b j else 0
  have lim : Tendsto (fun n => ∑' j, row n j) atTop (𝓝 (∑' _j : ℕ, (0:ℂ))) := by
    apply tendsto_tsum_of_dominated_convergence (hb.mul_left M)
    · intro j
      have h := (hu.comp (tendsto_sub_atTop_nat j)).mul_const (b j)
      apply (show Tendsto (fun n => u (n-j)*b j) atTop (𝓝 0) by simpa using h).congr'
      filter_upwards [eventually_ge_atTop j] with n hn
      simp [row,hn]
    · apply Eventually.of_forall
      intro n j
      by_cases hj : j ≤ n
      · simp [row,hj]; exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
      · simp [row,hj]
        exact mul_nonneg ((norm_nonneg (u 0)).trans (hd 0)) (norm_nonneg _)
  simp only [tsum_zero] at lim
  apply lim.congr'
  filter_upwards with n
  rw [tsum_eq_sum (s := range (n+1)) (by intro j hj; simp only [mem_range_succ_iff] at hj; simp [row,hj])]
  exact sum_congr rfl (fun j hj => by simp [row, mem_range_succ_iff.mp hj])

private theorem exp_terms (z : ℂ) : HasSum (expTerm z) (Complex.exp z) := by
  change HasSum (fun j : ℕ => z^j/(j.factorial : ℂ)) (Complex.exp z)
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem truncate_exp (z : ℂ) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (n+1), expTerm z j) atTop (𝓝 (Complex.exp z)) :=
  (exp_terms z).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem exp_convolution (z : ℂ) (n : ℕ) :
    (∑ j ∈ range (n+1), remainderTerm (n-j) * expTerm (tau*z) j) =
      scaledPoly n z + (∑ j ∈ range (n+1), expTerm (tau*z) j) +
      (-1 : ℂ)^n * (∑ j ∈ range (n+1), expTerm (-(tau*z)) j) := by
  rw [convolution_formula, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hle := mem_range_succ_iff.mp hj
  have hsign : (-1 : ℂ) ^ (n-j) = (-1)^n * (-1)^j := by
    calc
      _ = (-1 : ℂ)^(n-j) * ((-1)^j * (-1)^j) := by simp [← mul_pow]
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [remainderTerm, hsign, show -(tau*z) = (-1:ℂ)*(tau*z) by ring]
  simp only [expTerm, mul_pow]
  ring

/-- The excess of the zeta value above one decays geometrically. -/
private theorem zeta_weight (k : ℕ) (hk : 2 ≤ k) :
    (2:ℝ)^k * |zetaNat k - 1| ≤ 8 := by
  let a (j : ℕ) : ℝ := 1/(j:ℝ)^k
  let b (j : ℕ) : ℝ := 1/(j:ℝ)^2
  have hb : Summable b := hasSum_zeta_two.summable
  have ha : Summable a := hb.of_nonneg_of_le (fun j => by dsimp [a]; positivity) (by
    intro j
    by_cases hj : j=0
    · simp [a,b,hj, show k ≠ 0 by omega]
    dsimp [a,b]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ)≤ j) hk))
  have za := ha.sum_add_tsum_nat_add 2
  have zb := hb.sum_add_tsum_nat_add 2
  have sumA : ∑ j ∈ range 2, a j = 1 := by simp [sum_range_succ,a,show k ≠ 0 by omega]
  have sumB : ∑ j ∈ range 2, b j = 1 := by simp [sum_range_succ,b]
  have tailA : zetaNat k - 1 = ∑' j : ℕ, a (j+2) := by rw [sumA] at za; unfold zetaNat; linarith
  have boundB : (∑' j : ℕ, b (j+2)) ≤ 2 := by
    rw [sumB, show ∑' i, b i = Real.pi^2/6 from hasSum_zeta_two.tsum_eq] at zb
    nlinarith [Real.pi_lt_four, Real.pi_pos, mul_pos (sub_pos.mpr Real.pi_lt_four) (by positivity : 0 < 4+Real.pi)]
  rw [tailA, abs_of_nonneg (tsum_nonneg (fun j => by dsimp [a]; positivity)), ← tsum_mul_left]
  calc
    _ ≤ ∑' j : ℕ, 4*b (j+2) := by
      apply Summable.tsum_le_tsum _ (((summable_nat_add_iff 2).mpr ha).mul_left _)
        (((summable_nat_add_iff 2).mpr hb).mul_left _)
      intro j
      have htwo : (2:ℝ) ≤ ((j+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ j+2 by omega)
      have hpos : 0 < (((j+2:ℕ):ℝ)) := by positivity
      have ep := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) htwo (k-2)
      dsimp [a,b]
      rw [show k = (k-2)+2 by omega, pow_add, pow_add]
      field_simp
      nlinarith
    _ ≤ 8 := by rw [tsum_mul_left]; linarith

private theorem weighted_remainder (k : ℕ) :
    (2:ℝ)^k * ‖remainderTerm k‖ ≤ 16 := by
  rcases k with _|k
  · norm_num [remainderTerm,scaledNumber]
  rcases k with _|k
  · simp [remainderTerm,scaledNumber,bernoulliFun_one,tau,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hk : 2 ≤ k+2 := by omega
  have eq : remainderTerm (k+2) = (1-(zetaNat (k+2):ℂ))* (1+(-1)^(k+2)) := by
    rw [remainderTerm,scaled_eq _ hk]
    ring
  have hn : ‖(1 : ℂ) + (-1)^(k+2)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ)^(k+2)‖ := norm_add_le _ _
      _ = _ := by simp; norm_num
  have rh : ‖(1:ℂ) - (zetaNat (k+2):ℂ)‖ = |zetaNat (k+2)-1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [eq,norm_mul,rh,←mul_assoc]
  exact (mul_le_mul (zeta_weight _ hk) hn (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem positive_exp_series (r : ℝ) :
    HasSum (fun j:ℕ => r^j / (j.factorial:ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private theorem weight_exp (w : ℂ) (j : ℕ) :
    (2:ℝ)^j * ‖expTerm w j‖ = (2*‖w‖)^j/(j.factorial:ℝ) := by
  simp [expTerm, norm_pow, mul_pow, mul_div_assoc]

private theorem convolution_error (n : ℕ) (w : ℂ) :
    (2:ℝ)^n * ‖∑ j ∈ range (n+1), remainderTerm (n-j) * expTerm w j‖ ≤
      16 * Real.exp (2*‖w‖) := by
  calc
    _ ≤ (2:ℝ)^n * ∑ j ∈ range (n+1), ‖remainderTerm (n-j) * expTerm w j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ j ∈ range (n+1), ((2:ℝ)^(n-j)*‖remainderTerm (n-j)‖)*((2:ℝ)^j*‖expTerm w j‖) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have hn : (2:ℝ)^n = 2^(n-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel (mem_range_succ_iff.mp hj)]
      rw [hn,norm_mul]; ring
    _ ≤ ∑ j ∈ range (n+1), 16*((2*‖w‖)^j/(j.factorial:ℝ)) := by
      apply sum_le_sum; intro j _
      rw [←weight_exp]
      exact mul_le_mul_of_nonneg_right (weighted_remainder _) (by positivity)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have expSum := positive_exp_series (2*‖w‖)
      rw [←expSum.tsum_eq]
      exact expSum.summable.sum_le_tsum _ (by intros; positivity)

set_option maxHeartbeats 1200000 in
private theorem exp_tail_error (n : ℕ) (w : ℂ) :
    (2:ℝ)^n * ‖Complex.exp w - ∑ j ∈ range (n+1), expTerm w j‖ ≤ Real.exp (2*‖w‖) := by
  have ex := exp_terms w
  have hn : Summable (fun j:ℕ => ‖expTerm w j‖) := by
    simpa [expTerm,norm_div,norm_pow] using Real.summable_pow_div_factorial ‖w‖
  have tail : Complex.exp w - ∑ j ∈ range (n+1), expTerm w j = ∑' j, expTerm w (j+(n+1)) := by
    rw [←ex.tsum_eq,←ex.summable.sum_add_tsum_nat_add (n+1)]
    abel
  have U := positive_exp_series (2*‖w‖)
  rw [tail]
  calc
    _ ≤ (2:ℝ)^n * ∑' j:ℕ, ‖expTerm w (j+(n+1))‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((summable_nat_add_iff (n+1)).mpr hn)) (by positivity)
    _ ≤ ∑' j:ℕ, (2*‖w‖)^(j+(n+1)) / ((j+(n+1)).factorial:ℝ) := by
      rw [←tsum_mul_left]
      apply Summable.tsum_le_tsum _ (((summable_nat_add_iff (n+1)).mpr hn).mul_left _)
        ((summable_nat_add_iff (n+1)).mpr U.summable)
      intro j
      rw [←weight_exp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n ≤ j+(n+1) by omega)) (norm_nonneg _)
    _ ≤ _ := by
      have eq := U.summable.sum_add_tsum_nat_add (n+1)
      rw [U.tsum_eq] at eq
      have hpos : 0 ≤ ∑ j ∈ range (n+1), (2*‖w‖)^j/(j.factorial:ℝ) :=
        sum_nonneg (by intros; positivity)
      linarith

private theorem scaled_error (k : ℕ) (z : ℂ) :
    (2:ℝ)^k * ‖scaledPoly k z + (Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z)))‖
      ≤ 18*Real.exp (2*‖tau*z‖) := by
  let w := tau*z
  let a := ∑ j ∈ range (k+1), remainderTerm (k-j)*expTerm w j
  let b := Complex.exp w - ∑ j ∈ range (k+1), expTerm w j
  let d := Complex.exp (-w) - ∑ j ∈ range (k+1), expTerm (-w) j
  have eq : scaledPoly k z + (Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z))) =
      (a+b) + (-1:ℂ)^k*d := by dsimp [a,b,d,w]; rw [exp_convolution]; ring
  rw [eq]
  have h : ‖(a+b)+(-1:ℂ)^k*d‖ ≤ (‖a‖+‖b‖)+‖d‖ := by
    calc
      _ ≤ ‖a+b‖ + ‖(-1:ℂ)^k*d‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; simp; exact norm_add_le _ _
  have ha : (2:ℝ)^k * ‖a‖ ≤ 16*Real.exp (2*‖w‖) := convolution_error k w
  have hb : (2:ℝ)^k * ‖b‖ ≤ Real.exp (2*‖w‖) := exp_tail_error k w
  have hd : (2:ℝ)^k * ‖d‖ ≤ Real.exp (2*‖w‖) := by simpa [d] using exp_tail_error k (-w)
  have hsum := mul_le_mul_of_nonneg_left h (by positivity : 0≤ (2:ℝ)^k)
  rw [mul_add,mul_add] at hsum
  change _ ≤ 18 * Real.exp (2*‖w‖)
  linarith

theorem bernoulli_root_error (k : ℕ) (z : ℂ)
    (eq : ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0) :
    (2:ℝ)^k * ‖(Complex.exp (2*(Real.pi:ℂ)*Complex.I*z) + (-1:ℂ)^k*Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*z)))
      - (1+(-1:ℂ)^k)‖ ≤ 18*(Real.exp (2*‖2*(Real.pi:ℂ)*Complex.I*z‖)+1) := by
  let A := fun u:ℂ => scaledPoly k u + (Complex.exp (tau*u) + (-1:ℂ)^k*Complex.exp (-(tau*u)))
  have Heq : scaledPoly k z = scaledPoly k 0 := by simp [scaledPoly,eq]
  have diff : (Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z))) - (1+(-1:ℂ)^k) = A z - A 0 := by
    dsimp [A]; rw [Heq]; simp
  change (2:ℝ)^k * ‖(Complex.exp (tau*z) + (-1:ℂ)^k*Complex.exp (-(tau*z))) - (1+(-1:ℂ)^k)‖ ≤ _
  rw [diff]
  have hb : (2:ℝ)^k * ‖A 0‖ ≤ 18 := by simpa [A] using scaled_error k 0
  have ha : (2:ℝ)^k * ‖A z‖ ≤ 18*Real.exp (2*‖tau*z‖) := scaled_error k z
  have hs := mul_le_mul_of_nonneg_left (norm_sub_le (A z) (A 0)) (by positivity : 0 ≤ (2:ℝ)^k)
  rw [mul_add] at hs
  change _ ≤ 18*(Real.exp (2*‖tau*z‖)+1)
  linarith

private theorem parity_seq (s : ℕ) : Tendsto (fun n : ℕ => 2*n+s) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop B] with n hn
  omega

/-- Pointwise fixed-argument Bernoulli asymptotics, normalized by (2πi)^k/k!. -/
theorem bernoulli_parity_limit (z : ℂ) (s : ℕ) :
    Tendsto (fun k : ℕ => scaledPoly (2*k+s) z) atTop
      (𝓝 (-Complex.exp (tau*z) - (-1:ℂ)^s * Complex.exp (-(tau*z)))) := by
  have hnorm : Summable (fun j => ‖expTerm (tau*z) j‖) := by
    simpa [expTerm, norm_div, norm_pow] using Real.summable_pow_div_factorial ‖tau*z‖
  have hzero := (vanishing_convolution _ _ remainder_limit hnorm).comp (parity_seq s)
  have h1 := (truncate_exp (tau*z)).comp (parity_seq s)
  have h2 := (truncate_exp (-(tau*z))).comp (parity_seq s)
  have hh := (hzero.sub h1).sub (h2.const_mul ((-1:ℂ)^s))
  simp only [zero_sub] at hh
  apply hh.congr'
  filter_upwards with k
  dsimp [Function.comp_def]
  rw [exp_convolution, pow_add (-1:ℂ), pow_mul, neg_one_sq, one_pow, one_mul]
  ring

private theorem parity_nonzero (z : ℂ) (s : ℕ) (hs : s ≤ 1)
    (hz : Complex.exp (tau*z) ≠ 1) (hneg : s=1 → Complex.exp (tau*z)^2 ≠ 1) :
    ∀ᶠ k : ℕ in atTop, ((Polynomial.bernoulli (2*k+s)).map (algebraMap ℚ ℂ)).eval z ≠
      ((Polynomial.bernoulli (2*k+s)).map (algebraMap ℚ ℂ)).eval 0 := by
  have h := (bernoulli_parity_limit z s).sub (bernoulli_parity_limit 0 s)
  have e0 := Complex.exp_ne_zero (tau*z)
  have hnon : -Complex.exp (tau*z) - (-1:ℂ)^s * Complex.exp (-(tau*z)) -
      (-Complex.exp (tau*0) - (-1:ℂ)^s * Complex.exp (-(tau*0))) ≠ 0 := by
    rw [Complex.exp_neg, mul_zero, neg_zero, Complex.exp_zero]
    intro eq
    field_simp [e0] at eq
    interval_cases s
    · norm_num at eq
      have he : (Complex.exp (tau*z)-1)^2=0 := by linear_combination -eq
      have := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp he
      exact hz (sub_eq_zero.mp this)
    · norm_num at eq
      apply hneg rfl
      linear_combination -eq
  filter_upwards [h.eventually_ne hnon] with k hk
  intro he
  apply hk
  simp [scaledPoly, he]

theorem eventual_nonzero (z : ℂ) (hz : Complex.exp (tau*z)^2 ≠ 1) :
    ∀ᶠ n : ℕ in atTop, ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z ≠
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval 0 := by
  have h1 : Complex.exp (tau*z) ≠ 1 := fun h => hz (by rw [h]; norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (parity_nonzero z 0 (by decide) h1 (fun _ => hz))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (parity_nonzero z 1 (by decide) h1 (fun _ => hz))
  filter_upwards [eventually_ge_atTop (2 * max a b)] with n hn
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show n=2*k+0 by omega]; exact ha k (by omega)
  · rw [show n=2*k+1 by omega]; exact hb k (by omega)

private theorem exp_sq_one_iff (z : ℂ) : Complex.exp (tau*z)^2 = 1 ↔ ∃ a : ℤ, 2*z = a := by
  rw [sq, ← Complex.exp_add, Complex.exp_eq_one_iff]
  have ht : tau ≠ 0 := by
    unfold tau
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a,?_⟩
  · change tau*z + tau*z = a*tau at ha
    apply mul_left_cancel₀ ht
    linear_combination ha
  · change tau*z + tau*z = a*tau
    linear_combination tau*ha

private theorem bernoulli_to_powerSum (m : ℕ) (z : ℂ)
    (h : ((Polynomial.bernoulli (m+1)).map (algebraMap ℚ ℂ)).eval (z+1) ≠
      ((Polynomial.bernoulli (m+1)).map (algebraMap ℚ ℂ)).eval 0) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  simp only [f, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, map_div₀, map_one, map_add, map_natCast]
  apply mul_ne_zero (one_div_ne_zero (by exact_mod_cast (show m+1 ≠ 0 by omega)))
  apply sub_ne_zero.mpr
  simpa only [Polynomial.eval_zero_map] using h

private theorem eval_sum (n : ℕ) (x : ℚ) :
    (f n).eval x = (Polynomial.bernoulli (n+1)).eval (1+x) / (n+1) -
      (Polynomial.bernoulli (n+1)).eval 0 / (n+1) := by
  simp [f,Polynomial.eval_comp,add_comm x 1,smul_eq_mul]
  ring

private theorem eval_step (n : ℕ) (x : ℚ) :
    (f n).eval (x+1) = (f n).eval x + (x+1)^n := by
  rw [eval_sum,eval_sum,Polynomial.bernoulli_eval_one_add (n+1) (x+1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
  rw [add_comm 1 x]
  field_simp
  ring

private theorem eval_origin (n : ℕ) (hn : 0<n) : (f n).eval 0 = 0 := by
  rw [eval_sum, Polynomial.bernoulli_eval_one_add]
  simp [show n≠0 by omega]

private theorem eval_reflect (n : ℕ) (hn : 0<n) (x : ℚ) :
    (f n).eval (-x-1) = (-1)^(n+1) * (f n).eval x := by
  have hz := Polynomial.bernoulli_eval_one_sub (n+1) 1
  simp only [sub_self] at hz
  have h1 : (Polynomial.bernoulli (n+1)).eval 1 = (Polynomial.bernoulli (n+1)).eval 0 := by
    simpa only [add_zero, Nat.add_sub_cancel, zero_pow (show n≠0 by omega),mul_zero, add_zero]
      using Polynomial.bernoulli_eval_one_add (n+1) 0
  rw [h1] at hz
  rw [eval_sum, eval_sum, show (1:ℚ)+(-x-1)=1-(1+x) by ring, Polynomial.bernoulli_eval_one_sub]
  field_simp
  linear_combination -hz

private theorem integer_eval_ne_zero (n : ℕ) (hn : 0<n) (a : ℤ) (h0 : a≠0) (h1 : a≠-1) :
    (f n).eval (a : ℚ) ≠ 0 := by
  have hpos : ∀ j : ℕ, 0 < (f n).eval ((j+1:ℕ):ℚ) := by
    intro j
    induction j with
    | zero =>
      have hh := eval_step n 0
      simp [eval_origin n hn] at hh
      norm_num
      linarith
    | succ j ih =>
      rw [Nat.cast_succ,eval_step]
      positivity
  cases a with
  | ofNat k =>
    cases k with
    | zero => contradiction
    | succ k => exact (hpos k).ne'
  | negSucc k =>
    cases k with
    | zero => contradiction
    | succ k =>
      have he : ((Int.negSucc (k+1):ℤ):ℚ) = -((k+1:ℕ):ℚ)-1 := by push_cast; ring
      rw [he,eval_reflect n hn]
      exact mul_ne_zero (by norm_num) (hpos k).ne'

private theorem half_even (m : ℕ) (hm : 0 < m) (he : Even m) (a : ℤ) (ha : a≠0) :
    (f m).eval ((a:ℚ)-1/2) ≠ 0 := by
  let g (a : ℤ) := (f m).eval ((a:ℚ)-1/2)
  have hbase : g 0 = 0 := by
    have h := eval_reflect m hm (-1/2)
    have hs : (-1:ℚ)^(m+1) = -1 := by rw [pow_succ, he.neg_one_pow]; norm_num
    rw [hs] at h
    dsimp [g]
    norm_num at h ⊢
    linarith
  have hmono : StrictMono g := by
    apply strictMono_int_of_lt_succ
    intro i
    dsimp [g]
    rw [Int.cast_add, Int.cast_one, show (i:ℚ)+1-1/2=((i:ℚ)-1/2)+1 by ring, eval_step]
    apply lt_add_of_pos_right
    have hn : (i:ℚ)-1/2+1 ≠ 0 := by
      intro h
      have hh : (2:ℤ)*i = -1 := by exact_mod_cast (show (2:ℚ)*i = -1 by linarith)
      omega
    obtain ⟨v,hv⟩ := he
    rw [hv, pow_add]
    exact mul_self_pos.mpr (pow_ne_zero _ hn)
  intro h
  exact ha (hmono.injective (h.trans hbase.symm))

private theorem rat_root_transfer {q : ℚ} {P : ℚ[X]} (h : P.eval q ≠ 0) :
    (P.map (algebraMap ℚ ℂ)).eval (q:ℂ) ≠ 0 := by
  rw [← eq_ratCast (algebraMap ℚ ℂ) q, Polynomial.eval_map, Polynomial.eval₂_at_apply, eq_ratCast]
  exact_mod_cast h

theorem eventually_not_root (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ -1) (hhalf : z ≠ -1/2) :
    ∀ᶠ m : ℕ in atTop, ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  by_cases hint : ∃ a : ℤ, z = a
  · obtain ⟨a,rfl⟩ := hint
    filter_upwards [eventually_ge_atTop 1] with m hm
    have ha : a ≠ 0 := by rintro rfl; simp at h0
    have hb : a ≠ -1 := by rintro rfl; simp at h1
    simpa using rat_root_transfer (integer_eval_ne_zero m (by omega) a ha hb)
  by_cases hhalfInt : ∃ a : ℤ, 2*z=a
  · obtain ⟨a, ha⟩ := hhalfInt
    have hodd : Odd a := by
      rcases Int.even_or_odd a with ⟨b,hb⟩ | hd
      · exfalso; apply hint; refine ⟨b,?_⟩
        rw [hb] at ha
        push_cast at ha
        linear_combination ha/2
      · exact hd
    obtain ⟨j,hj⟩ := hodd
    have hz : z = (((j+1:ℤ):ℚ)-1/2:ℚ) := by
      rw [hj] at ha
      push_cast at ha ⊢
      linear_combination ha/2
    have hnj : j+1 ≠ 0 := by intro e; rw [e] at hz; apply hhalf; simpa [div_eq_mul_inv] using hz
    have hz1 : Complex.exp (tau*(z+1)) ≠ 1 := by
      intro e
      obtain ⟨b,hb⟩ := Complex.exp_eq_one_iff.mp e
      apply hint
      refine ⟨b-1,?_⟩
      push_cast
      have ht : tau ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      apply mul_left_cancel₀ ht
      change tau*(z+1) = b*tau at hb
      linear_combination hb
    obtain ⟨B,hB⟩ := eventually_atTop.mp (parity_nonzero (z+1) 0 (by decide) hz1 (fun h => (by omega : False).elim))
    filter_upwards [eventually_ge_atTop (2*B+1)] with m hm
    rcases Nat.even_or_odd m with he | ⟨u,hu⟩
    · rw [hz]
      exact rat_root_transfer (half_even m (by omega) he _ hnj)
    · apply bernoulli_to_powerSum
      rw [show m+1=2*(u+1)+0 by omega]
      exact hB _ (by omega)
  · have he : Complex.exp (tau*(z+1))^2 ≠ 1 := by
      intro h
      obtain ⟨b,hb⟩ := (exp_sq_one_iff (z+1)).mp h
      apply hhalfInt
      refine ⟨b-2,?_⟩
      push_cast
      linear_combination hb
    have hlim := eventual_nonzero (z+1) he
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hlim] with m hm
    exact bernoulli_to_powerSum _ _ hm

/-- A fixed power sum has finitely many complex roots, so the individual eventual
nonvanishing results can be made simultaneous. -/
theorem eventual_common_roots (n : ℕ) (hn : 0<n) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ℂ,
      ((f n).map (algebraMap ℚ ℂ)).eval z = 0 → ((f m).map (algebraMap ℚ ℂ)).eval z = 0 →
      z = 0 ∨ z = -1 ∨ z = -1/2 := by
  classical
  let P := (f n).map (algebraMap ℚ ℂ)
  have hp : P ≠ 0 := by
    intro e
    have hnz := rat_root_transfer (integer_eval_ne_zero n hn 1 (by decide) (by decide))
    apply hnz
    change P.eval _ = 0
    rw [e]; simp
  have hlim : ∀ᶠ m : ℕ in atTop, ∀ z ∈ P.roots.toFinset,
      ((f m).map (algebraMap ℚ ℂ)).eval z = 0 → z = 0 ∨ z = -1 ∨ z = -1/2 := by
    apply (eventually_all_finset _).mpr
    intro z _
    by_cases h : z = 0 ∨ z = -1 ∨ z = -1/2
    · exact Eventually.of_forall (fun _ _ => h)
    push Not at h
    filter_upwards [eventually_not_root z h.1 h.2.1 h.2.2] with m hm
    exact fun e => (hm e).elim
  filter_upwards [hlim] with m hm z hz
  exact hm z (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz))

end
end FaulhaberAsymptotics


/-!
The half-integer nonvanishing and the use of simple endpoint roots for even
indices follow dogaozden's low-index argument in PR #85309. Here they are
used with the second derivative at the endpoints for odd indices and with
root multiplicities after extending coefficients to the complex numbers.
-/

namespace FaulhaberComplexRootBridge

open Polynomial OMA.S_mse_5049175

private theorem even_bernoulli_ne_zero {n : ℕ} (h : Even n) (hn : 0 < n) :
    _root_.bernoulli n ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have he : n = 2 * k := by omega
  rw [he]
  intro hb
  have hs := hasSum_zeta_nat (k := k) (by omega)
  have hp := hs.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [hs.tsum_eq, hb] at hp
  norm_num at hp

private theorem odd_half_ne_zero {n : ℕ} (h : Odd n) (hn : 1 < n) : (f n).eval (-1 / 2) ≠ 0 := by
  have hb := even_bernoulli_ne_zero (n := n + 1)
    (by obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩) (by omega)
  intro hz
  have hh : (Polynomial.bernoulli (n + 1)).eval (2 : ℚ)⁻¹ = _root_.bernoulli (n + 1) := by
    simpa [f, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num, sub_eq_zero, Nat.cast_add_one,
      show (n : ℚ) + 1 ≠ 0 by positivity] using hz
  have hr := bernoulliFun_eval_half (n + 1)
  rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hh] at hr
  change (_root_.bernoulli (n + 1) : ℝ) = _ at hr
  have hb' : (_root_.bernoulli (n + 1) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 2 / (2 : ℝ) ^ (n + 1) - 1 = 1 :=
    mul_right_cancel₀ hb' (by linarith [hr] :
      (2 / (2 : ℝ) ^ (n + 1) - 1) * (_root_.bernoulli (n + 1) : ℝ) =
        1 * (_root_.bernoulli (n + 1) : ℝ))
  field_simp at hfactor
  linarith

private theorem power_sum_one {n : ℕ} (hn : 0 < n) : (f n).eval 1 = 1 := by
  have h := Polynomial.bernoulli_succ_eval 2 n
  simp only [Nat.succ_eq_add_one, Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one, zero_pow (by omega : n ≠ 0), one_pow, zero_add] at h
  have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
  simp [f, eval_comp, show (1 : ℚ) + 1 = 2 by norm_num, h, hn']

private theorem power_sum_ne_zero {n : ℕ} (hn : 0 < n) : f n ≠ 0 := by
  intro h
  simpa [h] using power_sum_one hn

private theorem first_derivative (n : ℕ) : (f n).derivative = (Polynomial.bernoulli n).comp (X + 1) := by
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [f, derivative_smul, derivative_sub, derivative_C, sub_zero,
    derivative_comp, derivative_bernoulli_add_one]
  simp only [derivative_add, derivative_X, derivative_one, add_zero, one_mul]
  have hconst : (n : ℚ[X]) + 1 = C ((n : ℚ) + 1) := by simp
  rw [hconst, C_mul_comp, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  simp [hn]

private theorem second_derivative (n : ℕ) : (f n).derivative.derivative =
    (n : ℚ[X]) * (Polynomial.bernoulli (n - 1)).comp (X + 1) := by
  rw [first_derivative, derivative_comp, derivative_bernoulli]
  simp

private theorem endpoint_even {n : ℕ} (hn : 1 < n) (he : Even n) {q : ℚ} (hq : q = 0 ∨ q = -1) :
    (f n).rootMultiplicity q ≤ 1 := by
  have hb := even_bernoulli_ne_zero he (by omega)
  have hDeriv : (derivative (f n)).eval q ≠ 0 := by
    rcases hq with rfl | rfl <;>
      simp [first_derivative, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n ≠ 1 by omega), hb]
  by_contra! h
  exact hDeriv (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h)

private theorem endpoint_odd {n : ℕ} (hn : 1 < n) (ho : Odd n) {q : ℚ} (hq : q = 0 ∨ q = -1) :
    (f n).rootMultiplicity q ≤ 2 := by
  have hb := even_bernoulli_ne_zero (n := n - 1)
    (by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩) (by omega)
  have hDeriv : (derivative (derivative (f n))).eval q ≠ 0 := by
    rcases hq with rfl | rfl <;>
      simp [second_derivative, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n - 1 ≠ 1 by
        obtain ⟨k, hk⟩ := ho; omega), hb, show n ≠ 0 by omega]
  by_contra! h
  exact hDeriv (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h)

private theorem half_even {n : ℕ} (hn : 1 < n) (he : Even n) : (f n).rootMultiplicity (-1 / 2) ≤ 1 := by
  have hDeriv : (derivative (f n)).eval (-1 / 2) ≠ 0 := by
    intro hz
    have hq : (Polynomial.bernoulli n).eval (2 : ℚ)⁻¹ = 0 := by
      simpa [first_derivative, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num] using hz
    have heq := bernoulliFun_eval_half n
    rw [bernoulliFun, show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply, hq] at heq
    have heq' : (2 / (2 : ℝ) ^ n - 1) * (_root_.bernoulli n : ℝ) = 0 := by simpa using heq.symm
    have hb : (_root_.bernoulli n : ℝ) ≠ 0 := by exact_mod_cast even_bernoulli_ne_zero he (by omega)
    have hp : (2 : ℝ) < 2 ^ n := by
      simpa only [pow_one] using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hn
    have hlt : 2 / (2 : ℝ) ^ n < 1 := (div_lt_iff₀ (by positivity)).2 (by simpa using hp)
    exact (ne_of_lt (sub_neg.mpr hlt)) ((mul_eq_zero.mp heq').resolve_right hb)
  by_contra! h
  exact hDeriv (Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity h)

private theorem half_odd {n : ℕ} (hn : 1 < n) (ho : Odd n) : (f n).rootMultiplicity (-1 / 2) = 0 :=
  rootMultiplicity_eq_zero (odd_half_ne_zero ho hn)

private theorem one_endpoints {r : ℚ} (hr : r = 0 ∨ r = -1) : 1 ≤ (f 1).rootMultiplicity r := by
  apply (rootMultiplicity_pos (power_sum_ne_zero (by decide : 0 < 1))).2
  rcases hr with rfl | rfl <;>
    norm_num [IsRoot, f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]

private theorem two_special {r : ℚ} (hr : (r = 0 ∨ r = -1) ∨ r = -1 / 2) :
    1 ≤ (f 2).rootMultiplicity r := by
  apply (rootMultiplicity_pos (power_sum_ne_zero (by decide : 0 < 2))).2
  rcases hr with (rfl | rfl) | rfl <;>
    norm_num [IsRoot, f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]

private theorem three_endpoints {r : ℚ} (hr : r = 0 ∨ r = -1) : 2 ≤ (f 3).rootMultiplicity r := by
  rw [le_rootMultiplicity_iff (power_sum_ne_zero (by decide : 0 < 3))]
  have hform : f 3 = C (1 / 4) * (X * (X + 1)) ^ 2 := by
    apply Polynomial.funext
    intro x
    norm_num [f, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose]
    ring
  have hlin : X - C r ∣ X * (X + 1) := by
    apply dvd_iff_isRoot.2
    rcases hr with rfl | rfl <;> norm_num [IsRoot]
  exact hform ▸ (pow_dvd_pow_of_dvd hlin 2).mul_left (C (1 / 4))

private theorem gcd_local_le (n m : ℕ) (hn : 1 < n) (hm : 1 < m) {r : ℚ}
    (hr : (r = 0 ∨ r = -1) ∨ r = -1 / 2) :
    (gcd (f n) (f m)).rootMultiplicity r ≤
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1).rootMultiplicity r := by
  classical
  have hnz := power_sum_ne_zero (by omega : 0 < n)
  have hmz := power_sum_ne_zero (by omega : 0 < m)
  have hg₁ : (gcd (f n) (f m)).rootMultiplicity r ≤ (f n).rootMultiplicity r := by
    simpa only [count_roots] using (Multiset.le_iff_count.mp (roots.le_of_dvd hnz (gcd_dvd_left (f n) (f m)))) r
  have hg₂ : (gcd (f n) (f m)).rootMultiplicity r ≤ (f m).rootMultiplicity r := by
    simpa only [count_roots] using (Multiset.le_iff_count.mp (roots.le_of_dvd hmz (gcd_dvd_right (f n) (f m)))) r
  by_cases ho : Odd n ∧ Odd m
  · rw [if_pos ho]
    rcases hr with hEnd | rfl
    · exact hg₁.trans ((endpoint_odd hn ho.1 hEnd).trans (three_endpoints hEnd))
    · rw [half_odd hn ho.1] at hg₁
      exact hg₁.trans (Nat.zero_le _)
  rw [if_neg ho]
  by_cases he : Even n ∧ Even m
  · rw [if_pos he]
    have hg : (f n).rootMultiplicity r ≤ 1 := by
      rcases hr with hEnd | rfl
      · exact endpoint_even hn he.1 hEnd
      · exact half_even hn he.1
    exact hg₁.trans (hg.trans (two_special hr))
  rw [if_neg he]
  rcases Nat.even_or_odd n with hnE | hnO
  · have hmO : Odd m := Nat.not_even_iff_odd.mp (fun hmE => he ⟨hnE, hmE⟩)
    rcases hr with hEnd | rfl
    · exact hg₁.trans ((endpoint_even hn hnE hEnd).trans (one_endpoints hEnd))
    · rw [half_odd hm hmO] at hg₂
      exact hg₂.trans (Nat.zero_le _)
  · have hmE : Even m := Nat.not_odd_iff_even.mp (fun hmO => ho ⟨hnO, hmO⟩)
    rcases hr with hEnd | rfl
    · exact hg₂.trans ((endpoint_even hm hmE hEnd).trans (one_endpoints hEnd))
    · rw [half_odd hn hnO] at hg₁
      exact hg₁.trans (Nat.zero_le _)

/-- With no other common complex roots, the rational gcd has the desired upper bound. -/
theorem gcd_bound_of_complex_roots (n m : ℕ) (hn : 1 < n) (hm : 1 < m)
    (hCommon : ∀ z : ℂ, ((f n).map (algebraMap ℚ ℂ)).eval z = 0 →
      ((f m).map (algebraMap ℚ ℂ)).eval z = 0 → z = 0 ∨ z = -1 ∨ z = -1 / 2) :
    gcd (f n) (f m) ∣ (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
  classical
  let φ := algebraMap ℚ ℂ
  let g := gcd (f n) (f m)
  let b := if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1
  have hg : g ≠ 0 := gcd_ne_zero_of_left (power_sum_ne_zero (by omega : 0 < n))
  have hg' : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hg
  have hd₁ : g.map φ ∣ (f n).map φ := (map_dvd_map' φ).2 (gcd_dvd_left _ _)
  have hd₂ : g.map φ ∣ (f m).map φ := (map_dvd_map' φ).2 (gcd_dvd_right _ _)
  have hRat (r : ℚ) (hr : (r = 0 ∨ r = -1) ∨ r = -1 / 2) :
      (g.map φ).rootMultiplicity (φ r) ≤ (b.map φ).rootMultiplicity (φ r) := by
    rw [← eq_rootMultiplicity_map φ.injective, ← eq_rootMultiplicity_map φ.injective]
    exact gcd_local_le n m hn hm hr
  apply (map_dvd_map' φ).1
  apply (IsAlgClosed.splits (g.map φ)).dvd_of_roots_le_roots hg'
  apply Multiset.le_iff_count.2
  intro z
  simp only [count_roots]
  by_cases hz : (g.map φ).IsRoot z
  · rcases hCommon z (hz.dvd hd₁) (hz.dvd hd₂) with rfl | rfl | rfl
    · simpa [φ] using hRat 0 (by norm_num)
    · simpa [φ] using hRat (-1) (by norm_num)
    · simpa [φ] using hRat (-1 / 2) (by norm_num)
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

theorem endpoint_multiplicity {n : ℕ} (hn : 1 < n) {q : ℚ} (hq : q = 0 ∨ q = -1) :
    (f n).rootMultiplicity q = if Even n then 1 else 2 := by
  have hRoot : (f n).IsRoot q := by
    rcases hq with rfl | rfl <;>
      simp [IsRoot, f, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n + 1 ≠ 1 by omega)]
  have hNonzero := power_sum_ne_zero (by omega : 0 < n)
  by_cases h : Even n
  · rw [if_pos h]
    exact Nat.le_antisymm (endpoint_even hn h hq) ((rootMultiplicity_pos hNonzero).2 hRoot)
  · rw [if_neg h]
    have ho := Nat.not_even_iff_odd.mp h
    have hd : (derivative (f n)).IsRoot q := by
      rcases hq with rfl | rfl <;>
        simp [IsRoot, first_derivative, eval_comp, ← bernoulli_eq_bernoulli'_of_ne_one (show n ≠ 1 by omega),
          bernoulli_eq_zero_of_odd ho hn]
    exact Nat.le_antisymm (endpoint_odd hn ho hq) ((one_lt_rootMultiplicity_iff_isRoot hNonzero).2 ⟨hRoot, hd⟩)

theorem half_multiplicity {n : ℕ} (hn : 1 < n) :
    (f n).rootMultiplicity (-1 / 2) = if Even n then 1 else 0 := by
  by_cases he : Even n
  · rw [if_pos he]
    have hOdd : Odd (n + 1) := by obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    have hb := bernoulli_eq_zero_of_odd hOdd (by omega : 1 < n + 1)
    have hrR := bernoulliFun_eval_half (n + 1)
    rw [hb, Rat.cast_zero, mul_zero, bernoulliFun,
      show (2 : ℝ)⁻¹ = (algebraMap ℚ ℝ) (2 : ℚ)⁻¹ by norm_num, eval_map_apply] at hrR
    have hrQ : (Polynomial.bernoulli (n + 1)).eval (2 : ℚ)⁻¹ = 0 := by
      apply (algebraMap ℚ ℝ).injective
      simpa only [map_zero] using hrR
    have hRoot : (f n).IsRoot (-1 / 2) := by
      simp [IsRoot, f, eval_comp, show (-1 / 2 : ℚ) + 1 = 2⁻¹ by norm_num, hrQ, hb]
    exact Nat.le_antisymm (half_even hn he) ((rootMultiplicity_pos (power_sum_ne_zero (by omega))).2 hRoot)
  · rw [if_neg he]
    exact half_odd hn (Nat.not_even_iff_odd.mp he)

end FaulhaberComplexRootBridge

open Complex Polynomial OMA.S_mse_5049175

namespace FaulhaberSeven

theorem quartic_root_bounds {z : ℂ} (h : 3 * (z ^ 2 + z) ^ 2 - 4 * (z ^ 2 + z) + 2 = 0) :
    ‖z + 1‖ ≤ 3 ∧ (1 / 8 : ℝ) ≤ |(z + 1).im| := by
  let t := z ^ 2 + z
  let w := z + (1 / 2 : ℂ)
  have ht : 3 * t ^ 2 - 4 * t + 2 = 0 := h
  have hre := congrArg Complex.re ht
  have him := congrArg Complex.im ht
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im] at hre him
  have hb : t.im ≠ 0 := by
    intro hb
    rw [hb] at hre
    nlinarith [sq_nonneg (t.re - 2 / 3)]
  have ha : t.re = 2 / 3 := by
    have he : (6 * t.re - 4) * t.im = 0 := by linear_combination him
    have hh : 6 * t.re - 4 = 0 := (mul_eq_zero.mp he).resolve_right hb
    linarith
  have hb2 : t.im ^ 2 = 2 / 9 := by
    rw [ha] at hre
    nlinarith
  have hw : w ^ 2 = t + (1 / 4 : ℂ) := by
    dsimp [w, t]
    ring
  have wr := congrArg Complex.re hw
  have wi := congrArg Complex.im hw
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] at wr wi
  have hd : w.re ^ 2 - w.im ^ 2 = 11 / 12 := by nlinarith [wr, ha]
  have hp : 2 * w.re * w.im = t.im := by linear_combination wi
  have hs : (w.re ^ 2 + w.im ^ 2) ^ 2 = 17 / 16 := by
    have hds := congrArg (fun x : ℝ => x ^ 2) hd
    have hps := congrArg (fun x : ℝ => x ^ 2) hp
    linear_combination hds + hps + hb2
  have huw : w.re ^ 2 + w.im ^ 2 ≤ 2 := by
    by_contra! hl
    nlinarith [mul_pos (sub_pos.mpr hl)
      (show 0 < w.re ^ 2 + w.im ^ 2 + 2 by positivity)]
  have hy : 1 / 64 ≤ w.im ^ 2 := by
    have hprod : w.re ^ 2 * w.im ^ 2 = 1 / 18 := by
      have hh := congrArg (fun x : ℝ => x ^ 2) hp
      linear_combination hh / 4 + hb2 / 4
    have hx : w.re ^ 2 ≤ 2 := by nlinarith [sq_nonneg w.im]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg w.im)]
  constructor
  · have hwn : ‖w‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hnorm : ‖w‖ ≤ 2 := by nlinarith [norm_nonneg w]
    have he : z + 1 = w + (1 / 2 : ℂ) := by dsimp [w]; ring
    rw [he]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
    calc
      ‖w + (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [hhalf]; linarith
  · have hi : (z + 1).im = w.im := by norm_num [w, Complex.add_im]
    rw [hi]
    by_contra! hl
    nlinarith [sq_abs w.im, abs_nonneg w.im, mul_pos (sub_pos.mpr hl)
      (show 0 < (1 / 8 : ℝ) + |w.im| by positivity)]

private theorem bernoulli_four : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
private theorem bernoulli_six : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
private theorem bernoulli_eight : _root_.bernoulli 8 = -1 / 30 := by decide +kernel

theorem f_seven_factor :
    f 7 = C (1 / 24) *
      (X ^ 2 * (X + 1) ^ 2 * (3 * (X ^ 2 + X) ^ 2 - 4 * (X ^ 2 + X) + 2)) := by
  have h3 : _root_.bernoulli 3 = 0 := by decide +kernel
  have h5 : _root_.bernoulli 5 = 0 := by decide +kernel
  have h7 : _root_.bernoulli 7 = 0 := by decide +kernel
  apply Polynomial.funext
  intro x
  norm_num [f, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli, Finset.sum_range_succ,
    h3, h5, h7, bernoulli_four, bernoulli_six, bernoulli_eight, Nat.choose]
  ring

theorem root_bounds {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) : ‖z + 1‖ ≤ 3 ∧ (1 / 8 : ℝ) ≤ |(z + 1).im| := by
  rw [f_seven_factor] at h
  norm_num [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_add] at h
  have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
  apply quartic_root_bounds
  exact h.resolve_left (not_or.mpr ⟨h0, hz1⟩)

private theorem exp_separation_positive {w : ℂ} (hw : (3 / 4 : ℝ) ≤ w.re) :
    (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ := by
  have large : (7 / 4 : ℝ) ≤ ‖exp w‖ := by
    rw [Complex.norm_exp]
    linarith [Real.add_one_le_exp w.re]
  have small : ‖exp (-w)‖ ≤ (4 / 7 : ℝ) := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    rw [Complex.norm_exp] at large
    linarith
  have hbig : (3 / 4 : ℝ) ≤ ‖exp w - 1‖ := by
    have h := norm_sub_norm_le (exp w) (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hsmall : (3 / 7 : ℝ) ≤ ‖1 - exp (-w)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (exp (-w))
    rw [norm_one] at h
    linarith
  have hprod : exp w * exp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · have heq : exp w + exp (-w) - 2 = (exp w - 1) * (1 - exp (-w)) := by
      linear_combination hprod
    rw [heq, norm_mul]
    exact (by norm_num : (1 / 8 : ℝ) ≤ (3 / 4) * (3 / 7)).trans
      (mul_le_mul hbig hsmall (by positivity) (norm_nonneg _))
  · linarith [norm_sub_norm_le (exp w) (exp (-w))]

theorem exp_separation {z : ℂ} (hz : (1 / 8 : ℝ) ≤ |z.im|) :
    let w := 2 * (Real.pi : ℂ) * I * z
    (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ := by
  let w := 2 * (Real.pi : ℂ) * I * z
  change (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖
  have hreal : w.re = -(2 * Real.pi * z.im) := by
    norm_num [w, Complex.mul_re, Complex.mul_im]
  have hlarge : (3 / 4 : ℝ) ≤ |w.re| := by
    rw [hreal, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_gt_three]
  rcases le_or_gt 0 w.re with hw | hw
  · apply exp_separation_positive
    simpa [abs_of_nonneg hw] using hlarge
  · rw [abs_of_neg hw, ← Complex.neg_re] at hlarge
    obtain ⟨he, ho⟩ := exp_separation_positive hlarge
    rw [neg_neg, add_comm (exp (-w))] at he
    rw [neg_neg, norm_sub_rev] at ho
    exact ⟨he, ho⟩

theorem root_exp_separation {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) :
    let w := 2 * (Real.pi : ℂ) * I * (z + 1)
    (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ ∧
    (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ :=
  exp_separation (root_bounds h h0 h1).2

end FaulhaberSeven

open Polynomial OMA.S_mse_5049175

namespace FaulhaberSeven

noncomputable def Q7 {R : Type*} [Ring R] : R[X] :=
  3 * X ^ 4 + 6 * X ^ 3 - X ^ 2 - 4 * X + 2

theorem no_common_root_of_not_dvd (hirr : Irreducible (Q7 : ℚ[X])) (m : ℕ)
    (hm : ¬ (Q7 : ℚ[X]) ∣ f m) {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0)
    (h0 : z ≠ 0) (h1 : z ≠ -1) : ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have he : (Q7 : ℚ[X]).aeval z = 0 := by
    rw [f_seven_factor] at h
    norm_num [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_add] at h
    have hz1 : z + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using h1
    have hq := h.resolve_left (not_or.mpr ⟨h0, hz1⟩)
    rw [show (Q7 : ℚ[X]) = 3 * (X ^ 2 + X) ^ 2 - 4 * (X ^ 2 + X) + 2 by unfold Q7; ring]
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] using hq
  intro hf
  apply hm ((hirr.dvd_iff_aeval_eq_zero he).mp _)
  rwa [Polynomial.aeval_def, ← Polynomial.eval_map]

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def q5 : (ZMod 5)[X] :=
  X ^ 4 + C 2 * X ^ 3 + C 3 * X ^ 2 + C 2 * X + C 4

private theorem q5_no_linear :
    ∀ a : ZMod 5, a ^ 4 + 2 * a ^ 3 + 3 * a ^ 2 + 2 * a + 4 ≠ 0 := by decide +kernel

private theorem q5_no_quadratic :
    ∀ a b c d : ZMod 5, ¬ (a + c = 2 ∧ b + a*c + d = 3 ∧ a*d + b*c = 2 ∧ b*d = 4) := by
  decide +kernel

private theorem q5_irreducible : Irreducible q5 := by
  have hmon : q5.Monic := by unfold q5; monicity!
  have hdeg : q5.natDegree = 4 := by unfold q5; compute_degree!
  have hne : q5 ≠ 1 := by intro h; rw [h, natDegree_one] at hdeg; omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne]
  intro p hp hpd hdiv
  rw [hdeg, Finset.mem_Ioc] at hpd
  obtain ⟨r, hr⟩ := hdiv
  have hrm : r.Monic := hp.of_mul_monic_left (hr ▸ hmon)
  have hrd : 4 = p.natDegree + r.natDegree := by
    rw [← hdeg, hr, natDegree_mul hp.ne_zero hrm.ne_zero]
  have hd : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
  rcases hd with hd | hd
  · obtain ⟨a, ha⟩ := isMonicOfDegree_one_iff.mp ⟨hd, hp⟩
    have he := congrArg (Polynomial.eval (-a)) hr
    rw [ha] at he
    apply q5_no_linear (-a)
    simpa [q5] using he
  · have hrd2 : r.natDegree = 2 := by omega
    obtain ⟨a, b, hpa⟩ := isMonicOfDegree_two_iff.mp ⟨hd, hp⟩
    obtain ⟨c, d, hrc⟩ := isMonicOfDegree_two_iff.mp ⟨hrd2, hrm⟩
    have hpoly : q5 = X ^ 4 + C (a + c) * X ^ 3 + C (b + a*c + d) * X ^ 2 +
        C (a*d + b*c) * X + C (b*d) := by
      rw [hr, hpa, hrc]
      simp only [map_add, map_mul]
      ring
    apply q5_no_quadratic a b c d
    have h3 := congrArg (fun s : (ZMod 5)[X] => s.coeff 3) hpoly
    have h2 := congrArg (fun s : (ZMod 5)[X] => s.coeff 2) hpoly
    have h1 := congrArg (fun s : (ZMod 5)[X] => s.coeff 1) hpoly
    have h0 := congrArg (fun s : (ZMod 5)[X] => s.coeff 0) hpoly
    simp only [q5, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
    norm_num at h3 h2 h1 h0
    exact ⟨h3.symm, h2.symm, h1.symm, h0.symm⟩

private theorem q7_int_primitive : (Q7 : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff r (Q7 : ℤ[X])).mp hr 2
  have hcoeff : (Q7 : ℤ[X]).coeff 2 = -1 := by
    norm_num [Q7, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  rw [hcoeff] at hc
  exact isUnit_of_dvd_unit hc isUnit_neg_one

private theorem q7_int_irreducible : Irreducible (Q7 : ℤ[X]) := by
  let φ : ℤ →+* ZMod 5 := Int.castRingHom _
  have hm : (Q7 : ℤ[X]).map φ = q5 * C 3 := by
    have h3 : C (3 : ZMod 5) * C (3 : ZMod 5) = (-1 : (ZMod 5)[X]) := by
      rw [← C_mul, ← C_1, ← C_neg]
      congr 1
    have h4 : C (4 : ZMod 5) * C (3 : ZMod 5) = (2 : (ZMod 5)[X]) := by
      rw [← C_mul, ← C_ofNat 2]
      congr 1
    have h2 : C (2 : ZMod 5) * C (3 : ZMod 5) = (6 : (ZMod 5)[X]) := by
      simp only [C_ofNat]
      ring
    have h6 : (6 : (ZMod 5)[X]) = -4 := by
      rw [← C_ofNat 6, ← C_ofNat 4, ← C_neg]
      congr 1
    simp [Q7, q5, φ]
    simp only [C_ofNat] at h2 h3 h4 ⊢
    linear_combination -h2 * (X^3 + X) - h3 * X^2 - h4 - h6 * X
  have hirr : Irreducible ((Q7 : ℤ[X]).map φ) := by
    rw [hm, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide)))]
    exact q5_irreducible
  have hlc : (Q7 : ℤ[X]).leadingCoeff = 3 := by
    have hn : (Q7 : ℤ[X]).natDegree = 4 := by unfold Q7; compute_degree!
    rw [← coeff_natDegree, hn]
    norm_num [Q7, coeff_add, coeff_sub, coeff_X_pow, coeff_natCast_mul, coeff_X]
  have hlead : φ ((Q7 : ℤ[X]).leadingCoeff) ≠ 0 := by rw [hlc]; decide
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b hab => ?_⟩
  have hmul : (Q7 : ℤ[X]).map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hcoeff : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rwa [← map_mul, ← leadingCoeff_mul, ← hab]
  have unit_of_map (p : ℤ[X]) (hd : p ∣ (Q7 : ℤ[X]))
      (hl : φ p.leadingCoeff ≠ 0) (hu : IsUnit (p.map φ)) : IsUnit p := by
    have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_iff.mpr (Or.inl hl)] at hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg] at hd ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp q7_int_primitive _ hd)
  obtain ha | hb := hirr.isUnit_or_isUnit hmul
  · exact Or.inl (unit_of_map a ⟨b, hab⟩ (left_ne_zero_of_mul hcoeff) ha)
  · exact Or.inr (unit_of_map b ⟨a, hab.trans (mul_comm a b)⟩ (right_ne_zero_of_mul hcoeff) hb)

theorem q7_irreducible : Irreducible (Q7 : ℚ[X]) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q7_int_primitive).mp q7_int_irreducible
  simpa [Q7] using h

theorem finite_no_common_root (m : ℕ) (hm : ¬ (Q7 : ℚ[X]) ∣ f m)
    {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0) (h0 : z ≠ 0) (h1 : z ≠ -1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 :=
  no_common_root_of_not_dvd q7_irreducible m hm h h0 h1

end FaulhaberSeven

open Complex Polynomial OMA.S_mse_5049175

namespace FaulhaberSeven

/-- The explicit Bernoulli error bound needed for the seventh power sum. -/
def BernoulliRootError : Prop :=
  ∀ (k : ℕ) (z : ℂ),
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0 →
    let w := 2 * (Real.pi : ℂ) * I * z
    (2 : ℝ) ^ k * ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ ≤
      18 * (Real.exp (2 * ‖w‖) + 1)

theorem bernoulli_large_ne (err : BernoulliRootError) (k : ℕ) (hk : 90 ≤ k)
    {z : ℂ} (hn : ‖z‖ ≤ 3) (hi : (1 / 8 : ℝ) ≤ |z.im|) :
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval z ≠
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval 0 := by
  intro heq
  let w := 2 * (Real.pi : ℂ) * I * z
  have he := err k z heq
  change (2 : ℝ) ^ k * ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ ≤
      18 * (Real.exp (2 * ‖w‖) + 1) at he
  obtain ⟨heven, hodd⟩ := exp_separation hi
  change (1 / 8 : ℝ) ≤ ‖exp w + exp (-w) - 2‖ at heven
  change (1 / 8 : ℝ) ≤ ‖exp w - exp (-w)‖ at hodd
  have hlead : (1 / 8 : ℝ) ≤
      ‖(exp w + (-1 : ℂ) ^ k * exp (-w)) - (1 + (-1 : ℂ) ^ k)‖ := by
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow]
      simpa [one_add_one_eq_two] using heven
    · rw [h.neg_one_pow]
      simpa [sub_eq_add_neg] using hodd
  have hw : 2 * ‖w‖ ≤ 48 := by
    have hw' : ‖w‖ = 2 * Real.pi * ‖z‖ := by
      simp [w, abs_of_nonneg Real.pi_pos.le]
    rw [hw']
    have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_lt_four]
  have hexp : Real.exp (2 * ‖w‖) ≤ (3 : ℝ) ^ 48 := calc
    _ ≤ Real.exp 48 := Real.exp_le_exp.mpr hw
    _ = Real.exp 1 ^ 48 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  have hscale : (2 : ℝ) ^ 90 ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have hlow := mul_le_mul_of_nonneg_left hlead (show 0 ≤ (2 : ℝ) ^ k by positivity)
  have hnumber : 18 * ((3 : ℝ) ^ 48 + 1) < (2 : ℝ) ^ 90 * (1 / 8) := by norm_num
  linarith

theorem f_large_no_common_root (err : BernoulliRootError) (m : ℕ) (hm : 90 ≤ m)
    {z : ℂ} (h : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0) (h0 : z ≠ 0) (h1 : z ≠ -1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  obtain ⟨hn, hi⟩ := root_bounds h h0 h1
  have hnz := bernoulli_large_ne err (m + 1) (by omega) hn hi
  simp only [f, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, map_div₀, map_one, map_add, map_natCast]
  apply mul_ne_zero (one_div_ne_zero (by exact_mod_cast (show m + 1 ≠ 0 by omega)))
  apply sub_ne_zero.mpr
  simpa only [Polynomial.eval_zero_map] using hnz

end FaulhaberSeven

open OMA.S_mse_5049175 Polynomial Finset

namespace FaulhaberSevenFinite

noncomputable abbrev quartic : ℚ[X] := FaulhaberSeven.Q7

private def blockValue (k : ℕ) : ℚ :=
  let x : ℚ := k
  3 * x^4 + 6 * x^3 - x^2 - 4*x + 2

private theorem eval_quartic (k : ℕ) : quartic.eval (k : ℚ) = blockValue k := by
  simp [quartic, FaulhaberSeven.Q7, blockValue]

private theorem block_ne_zero (k : ℕ) : blockValue k ≠ 0 := by
  change 3 * (k:ℚ)^4 + 6 * (k:ℚ)^3 - (k:ℚ)^2 - 4*(k:ℚ) + 2 ≠ 0
  nlinarith [sq_nonneg (3*(k:ℚ)^2 + 3*(k:ℚ) - 2)]

private def sumTo {A : Type} [AddMonoid A] (g : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => sumTo g n + g n

private theorem sumTo_eq {A : Type} [AddCommMonoid A] (g : ℕ → A) (n : ℕ) :
    sumTo g n = ∑ k ∈ range n, g k := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

private def powerSum (m k : ℕ) : ℕ := sumTo (fun i => i^m) (k+1)

private theorem powerSum_eval (m k : ℕ) : (f m).eval (k:ℚ) = (powerSum m k : ℚ) := by
  have h := sum_range_pow_eq_bernoulli_sub (k+1) m
  push_cast at h
  have hm : (m:ℚ) + 1 ≠ 0 := by positivity
  simp only [f, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
    eval_one, bernoulli_eval_zero]
  rw [← h, powerSum, sumTo_eq]
  push_cast
  field_simp

private theorem degree_f (m : ℕ) : (f m).natDegree ≤ m+1 := by
  have hb : (Polynomial.bernoulli (m+1)).natDegree ≤ m+1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_bernoulli, if_neg (by omega)]
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (by simp)
  have hx : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  exact natDegree_comp_le.trans (by simpa [hx] using hb)

private def binWeight (n k : ℕ) : ℤ :=
  (-1 : ℤ)^(n-k) * (n.factorial / (k.factorial * (n-k).factorial) : ℕ)

private def witness (m : ℕ) : ℚ :=
  let n := m+2
  sumTo (fun k => (binWeight n k : ℚ) * ((powerSum m k : ℚ) / blockValue k)) (n+1)

theorem not_dvd_of_witness {m : ℕ} (h : witness m ≠ 0) : ¬ quartic ∣ f m := by
  rintro ⟨q, hq⟩
  have eqv (i : ℕ) : q.eval (i:ℚ) = (powerSum m i : ℚ) / blockValue i := by
    apply (eq_div_iff (block_ne_zero i)).mpr
    rw [← powerSum_eval, hq, eval_mul, eval_quartic, mul_comm]
  have deg : q.natDegree < m+2 := by
    by_cases hz : q = 0
    · simp [hz]
    have hnq : quartic ≠ 0 := fun e => block_ne_zero 0 (by rw [← eval_quartic, e, eval_zero])
    have hd := degree_f m
    rw [hq, natDegree_mul hnq hz] at hd
    omega
  have e := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [zero_add, nsmul_one, Pi.zero_apply, zsmul_eq_mul] at e
  apply h
  rw [witness, sumTo_eq]
  convert e using 1
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ m+2 := by simpa using hi
  simp [binWeight, Nat.choose_eq_factorial_div_factorial hi', eqv]

theorem six_no_quartic : ¬ quartic ∣ f 6 := not_dvd_of_witness (by decide +kernel)

set_option maxHeartbeats 1200000 in
private theorem check_8_23 (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 23) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_24_39 (m : ℕ) (lo : 24 ≤ m) (hi : m ≤ 39) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_40_55 (m : ℕ) (lo : 40 ≤ m) (hi : m ≤ 55) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_56_71 (m : ℕ) (lo : 56 ≤ m) (hi : m ≤ 71) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_72_87 (m : ℕ) (lo : 72 ≤ m) (hi : m ≤ 87) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1200000 in
private theorem check_88_90 (m : ℕ) (lo : 88 ≤ m) (hi : m ≤ 90) : witness m ≠ 0 := by
  interval_cases m <;> decide +kernel

/-- The quartic factor of the seventh Faulhaber polynomial divides none of the
power sums with exponents eight through ninety. -/
theorem finite_no_quartic (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 90) : ¬ quartic ∣ f m := by
  apply not_dvd_of_witness
  by_cases h : m ≤ 23
  · exact check_8_23 m lo h
  by_cases h : m ≤ 39
  · exact check_24_39 m (by omega) h
  by_cases h : m ≤ 55
  · exact check_40_55 m (by omega) h
  by_cases h : m ≤ 71
  · exact check_56_71 m (by omega) h
  by_cases h : m ≤ 87
  · exact check_72_87 m (by omega) h
  exact check_88_90 m (by omega) hi

end FaulhaberSevenFinite

namespace FaulhaberSeven

/-- Every distinct partner of exponent seven in the remaining range has only
the two endpoint roots in common with it. -/
theorem seven_nonstandard_excluded (m : ℕ) (hm : 5 < m) (hne : m ≠ 7)
    {z : ℂ} (h : ((f 7).map (algebraMap ℚ ℂ)).IsRoot z) (h0 : z ≠ 0) (h1 : z ≠ -1) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  have hz : (f 7).eval₂ (algebraMap ℚ ℂ) z = 0 := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_map] using h
  by_cases big : 90 ≤ m
  · exact f_large_no_common_root FaulhaberAsymptotics.bernoulli_root_error m big hz h0 h1
  apply finite_no_common_root m _ hz h0 h1
  by_cases six : m = 6
  · subst m; exact FaulhaberSevenFinite.six_no_quartic
  · exact FaulhaberSevenFinite.finite_no_quartic m (by omega) (by omega)

end FaulhaberSeven

/-!
# The common roots of the sixth power sum and another power sum

Write t = X(X + 1). The nonclassical factor of the sixth power sum is
3t² − 3t + 1. For every reciprocal root y of this factor in the algebraic
closure of the 3-adic numbers, the reciprocal equation gives ‖y‖⁴ = 1/3.
The Bernoulli polynomial identity expresses a common root as the vanishing
of a finite row with terms binom(k,j) B′(j) yʲ, where k = m + 1.

A first norm comparison leaves k ≡ 1 modulo 3. For k = 7 + h > 7 in
this residue class, subtract the vanishing seventh row. The order-four
term has norm 3 ‖h‖ and each other term has strictly smaller norm.
The estimate for all higher terms follows from von Staudt–Clausen and
the binomial translation divisibility bound below. Direct computations
handle the shorter rows. Rational coprimality then transfers the result
to the complex numbers.

The source problem is https://math.stackexchange.com/questions/5049175 .
-/

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

namespace FaulhaberSix

open Finset

/-- Every Mahler coefficient of a translation by a multiple of 3^l
loses at most the base-three logarithm of its order. -/
theorem choose_translation_dvd {h l j : ℕ} (div : 3^l ∣ h)
    {r : ℕ} (pos : 0 < r) (small : r ≤ j) :
    3^(l - Nat.log 3 j) ∣ h.choose r := by
  by_cases zero : h.choose r = 0
  · simp [zero]
  have rh : r ≤ h := by by_contra! contra; exact zero (Nat.choose_eq_zero_of_lt contra)
  have hpos : 0 < h := by omega
  obtain ⟨h',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨r',rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have eq := Nat.add_one_mul_choose_eq h' r'
  have v := congrArg (padicValNat 3) eq
  rw [padicValNat.mul (by omega) (Nat.choose_pos (by omega)).ne',
      padicValNat.mul zero (by omega)] at v
  have logle := (padicValNat_le_nat_log (p:=3) (r'+1)).trans (Nat.log_mono_right (b:=3) small)
  have hd := (padicValNat_dvd_iff_le (by omega : h'+1≠0)).mp div
  apply (padicValNat_dvd_iff_le zero).mpr
  omega

/-- A finite-difference version of the Lipschitz estimate, valid also
when the bottom binomial entry exceeds the top one. -/
theorem choose_translate {h l : ℕ} (div : 3^l ∣ h) (a j : ℕ) :
    (3:ℤ)^(l-Nat.log 3 j) ∣ ((h+a).choose j:ℤ) - (a.choose j:ℤ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.cast_add, add_sub_cancel_right]
  push_cast
  apply Finset.dvd_sum
  intro i hi
  have D := choose_translation_dvd div (r:=i+1) (by omega)
    (by have := Finset.mem_range.mp hi; omega : i+1 ≤ j)
  have DD : (3:ℤ)^(l-Nat.log 3 j) ∣ (h.choose (i+1):ℤ) := by exact_mod_cast D
  exact dvd_mul_of_dvd_left DD _

/-- This strict inequality gives the unique leading 3-adic term
in the Bernoulli comparison at every index greater than four. -/
theorem four_log_lt {j : ℕ} (hj : 5 ≤ j) : 4 * Nat.log 3 j < j := by
  have power (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l hl ih => rw [pow_succ]; omega
  by_cases small : Nat.log 3 j < 2
  · omega
  · exact (power _ (by omega)).trans_le (Nat.pow_log_le_self 3 (by omega))

end FaulhaberSix

namespace FaulhaberSix

abbrev K := PadicAlgCl 3
open Finset IsUltrametricDist

theorem norm_nat (n : ℕ) : ‖(n:K)‖ = ‖(n:ℚ_[3])‖ := by
  rw [← PadicAlgCl.norm_extends 3 (n:ℚ_[3])]
  congr 1

theorem norm_int (n : ℤ) : ‖(n:K)‖ = ‖(n:ℚ_[3])‖ := by
  rw [← PadicAlgCl.norm_extends 3 (n:ℚ_[3])]
  congr 1

theorem norm_nat_le (n : ℕ) : ‖(n:K)‖ ≤ 1 := by
  rw [norm_nat]
  exact_mod_cast Padic.norm_int_le_one (p:=3) (n:ℤ)

theorem norm_three : ‖(3:K)‖ = 1/3 := by
  simpa [norm_nat, one_div] using (norm_nat 3).trans (Padic.norm_p (p:=3))

theorem norm_two : ‖(2:K)‖ = 1 := (norm_nat 2).trans
  ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr (by decide))

theorem sub_le_max (a b : K) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max a (-b)

theorem sub_dominant (a b : K) (h : ‖a‖<‖b‖) : ‖a-b‖ = ‖b‖ := by
  have hab := sub_le_max a b
  have rev := sub_le_max a (a-b)
  rw [sub_sub_cancel] at rev
  rcases le_max_iff.mp rev with low | high
  · exact False.elim (h.not_ge low)
  · exact le_antisymm (hab.trans (max_le h.le le_rfl)) high

/-- The reciprocal of every nontrivial root of the sixth power sum has
3-adic norm whose fourth power is one third. -/
theorem sixth_root_norm {y : K} (eq : y^4-3*y^3+6*y+3 = 0) :
    ‖y‖ < 1 ∧ ‖y‖^4 = 1/3 := by
  have pol : y^4 = (3:K)*(y^3-2*y-1) := by linear_combination eq
  have norms := congrArg norm pol
  rw [norm_pow, norm_mul, norm_three] at norms
  have top : ‖y^3-2*y-1‖ ≤ max (max (‖y‖^3) ‖y‖) 1 := by
    refine (sub_le_max _ _).trans (max_le_max ?_ (by simp))
    have h := sub_le_max (y^(3:ℕ)) (2*y)
    rw [norm_pow,norm_mul,norm_two,one_mul] at h
    exact h
  have ly : ‖y‖ < 1 := by
    by_contra! ge
    have ub : ‖y‖ ≤ ‖y‖^3 := by simpa using pow_le_pow_right₀ ge (show 1≤3 by decide)
    rw [max_eq_left ub,max_eq_left (ge.trans ub)] at top
    have pp : 0 < ‖y‖^3 := by positivity
    have lower := mul_le_mul_of_nonneg_left ge pp.le
    nlinarith only [norms, top, lower,pp]
  have tail : ‖y^3-2*y‖ < 1 := by
    have small := sub_le_max (y^3) (2*y)
    simp only [norm_mul,norm_pow,norm_two,one_mul] at small
    exact small.trans_lt (max_lt (pow_lt_one₀ (norm_nonneg _) ly (by decide)) ly)
  have one := sub_dominant (y^3-2*y) 1 (by simpa using tail)
  simp only [norm_one] at one
  exact ⟨ly, by linarith⟩

/-- The von Staudt–Clausen denominator bound at 3, in the norm on the
algebraic closure, controls every Bernoulli coefficient at once. -/
theorem norm_bernoulli_even (k : ℕ) : ‖(bernoulli (2*k):K)‖ ≤ 3 := by
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  have eq := congrArg (fun t : ℚ => (t:K)) hz
  push_cast at eq
  rw [eq_comm, ← eq_sub_iff_add_eq] at eq
  rw [eq]
  apply (sub_le_max _ _).trans
  apply max_le
  · exact (by rw [norm_int]; exact Padic.norm_int_le_one z : ‖(z:K)‖≤1).trans (by norm_num)
  · apply norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro p hp
    have prime := (mem_filter.mp hp).2.1
    rw [one_div, norm_inv]
    by_cases same : p=3
    · subst p; norm_num [norm_three]
    · have unit : ‖(p:K)‖ = 1 := (norm_nat p).trans
        ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr ((Nat.coprime_primes (by decide) prime).mpr (Ne.symm same)))
      norm_num [unit]

end FaulhaberSix

namespace FaulhaberSix

open Finset

theorem bernoulli_prime_norm (j : ℕ) : ‖(bernoulli' j : K)‖ ≤ 3 := by
  rcases Nat.even_or_odd j with ⟨a,rfl⟩ | odd
  · rw [← two_mul, ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2*a ≠ 1)]
    exact norm_bernoulli_even a
  · by_cases eq : j=1
    · subst j; rw [bernoulli'_one]; push_cast; norm_num [norm_two]
    · rw [← bernoulli_eq_bernoulli'_of_ne_one eq, bernoulli_eq_zero_of_odd odd
          (by obtain ⟨a,ha⟩ := odd; omega)]
      norm_num

theorem three_pow_dvd_norm {z : ℤ} {t : ℕ} (ht : (3:ℤ)^t ∣ z) :
    ‖(z:K)‖ ≤ (3:ℝ) ^ (-(t:ℤ)) := by
  rw [norm_int]
  exact (Padic.norm_int_le_pow_iff_dvd z t).mpr ht

theorem norm_nat_exact (h : ℕ) (hp : 0<h) :
    ‖(h:K)‖ = (3:ℝ)^(-(padicValNat 3 h : ℤ)) := by
  rw [norm_nat, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hp.ne'), Padic.valuation_natCast]
  norm_num

theorem choose_diff_norm (h a j : ℕ) (hp : 0<h) :
    ‖(((h+a).choose j:ℤ) - (a.choose j:ℤ) : K)‖ ≤ ‖(h:K)‖ * 3^(Nat.log 3 j) := by
  let l := padicValNat 3 h
  have trans := choose_translate (h:=h) (l:=l) pow_padicValNat_dvd a j
  have H := three_pow_dvd_norm trans
  rw [norm_nat_exact h hp]
  simp only [Int.cast_sub, Int.cast_natCast] at H ⊢
  refine H.trans ?_
  rw [← zpow_natCast (3:ℝ) (Nat.log 3 j), ← zpow_add₀ (by norm_num)]
  apply zpow_le_zpow_right₀ (by norm_num)
  change -((l-Nat.log 3 j : ℕ):ℤ) ≤ -(l:ℤ) + (Nat.log 3 j:ℤ)
  omega

theorem bernoulli_four_norm : ‖(bernoulli' 4:K)‖ = 3 := by
  rw [bernoulli'_four]
  push_cast
  have ten : ‖(10:K)‖=1 := (norm_nat 10).trans
    ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr (by decide))
  rw [show (30:K)=3*10 by norm_num,norm_div,norm_mul,norm_neg,norm_one,norm_three,ten]
  norm_num

theorem choose_four_difference (h : ℕ) :
    24*((h+7).choose 4) = h*(h^3+22*h^2+179*h+638)+840 := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (h+7) 4
  norm_num [Nat.descFactorial,Nat.factorial] at he

  rw [show h+7-3=h+4 by omega, show h+7-2=h+5 by omega] at he
  nlinarith [he]

theorem four_difference_norm {h : ℕ} (div : 3 ∣ h) :
    ‖(((h+7).choose 4:ℤ) - ((7:ℕ).choose 4:ℤ) : K)‖ = 3*‖(h:K)‖ := by
  let z := h^3+22*h^2+179*h+638
  have unit : ‖(z:K)‖=1 := (norm_nat z).trans ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by
      obtain ⟨t,rfl⟩ := div
      have zEq : z = 3*(9*t^3+66*t^2+179*t+212)+2 := by dsimp [z]; ring
      omega)))
  have n8 : ‖(8:K)‖=1 := (norm_nat 8).trans ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr (by decide))
  have n24 : ‖(24:K)‖ = 1/3 := by
    rw [show (24:K)=3*8 by norm_num,norm_mul,norm_three,n8,mul_one]
  have he : (24:K)*(((h+7).choose 4:ℤ) - ((7:ℕ).choose 4:ℤ)) = (h:K)*(z:K) := by
    have e := congrArg (fun n : ℕ => (n:K)) (choose_four_difference h)
    push_cast at e ⊢
    dsimp [z]; push_cast
    norm_num only [show (7:ℕ).choose 4 = 35 by decide, Nat.cast_ofNat]
    linear_combination e
  have H := congrArg norm he
  rw [norm_mul,norm_mul,n24,unit,mul_one] at H
  linarith

/-- The term of binomial order four has strictly larger 3-adic norm
than every term of binomial order greater than four in the comparison
with the sixth power sum. -/
theorem higher_term_strict {y : K} (root : y^4-3*y^3+6*y+3=0)
    {h j : ℕ} (hp : 0<h) (hj : 5≤j) :
    ‖(((h+7).choose j:K) - ((7:ℕ).choose j:K)) * (bernoulli' j:K) * y^j‖ < 3*‖(h:K)‖ := by
  obtain ⟨lt1,four⟩ := sixth_root_norm root
  have pos : 0 < ‖y‖ := by by_contra! z; have zero := le_antisymm z (norm_nonneg y); rw [zero] at four; norm_num at four
  have gap := four_log_lt hj
  have compare : ‖y‖^j < ‖y‖^(4*Nat.log 3 j) := pow_lt_pow_right_of_lt_one₀ pos lt1 gap
  rw [pow_mul,four] at compare
  have weight : (3:ℝ)^(Nat.log 3 j)*‖y‖^j < 1 := by
    have := mul_lt_mul_of_pos_left compare (show 0<(3:ℝ)^Nat.log 3 j by positivity)
    simpa [← mul_pow] using this
  have ph : 0 < ‖(h:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hp.ne')
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (‖(h:K)‖ * 3^(Nat.log 3 j)) * 3 * ‖y‖^j := by
      gcongr
      · exact choose_diff_norm h 7 j hp
      · exact bernoulli_prime_norm j
    _ = (3*‖(h:K)‖) * (3^Nat.log 3 j * ‖y‖^j) := by ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) weight

end FaulhaberSix

namespace FaulhaberSix

open Finset IsUltrametricDist

theorem strict_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → K)
    (v : ℝ) (vp : 0 < v) (hb : ∀ i ∈ S, ‖f i‖ < v) :
    ‖∑ i ∈ S, f i‖ < v := by
  induction S using Finset.induction_on with
  | empty => simpa using vp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hb i (mem_insert_self ..))
      (ih (fun j hj => hb j (mem_insert_of_mem hj))))

theorem nonzero_of_unique {S : Finset ℕ} (f : ℕ → K) {r : ℕ} (hr : r ∈ S)
    (positive : 0 < ‖f r‖) (better : ∀ j ∈ S, j ≠ r → ‖f j‖ < ‖f r‖) :
    ∑ i ∈ S, f i ≠ 0 := by
  intro zero
  have bound := strict_sum (S.erase r) f ‖f r‖ positive (by
    intro j hj; exact better j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  have eq := Finset.sum_erase_add S f hr
  rw [zero] at eq
  have hz : ∑ j ∈ S.erase r, f j = -f r := eq_neg_of_add_eq_zero_left eq
  rw [hz,norm_neg] at bound
  exact lt_irrefl _ bound

/-- Exact fourth-root scale of the positive characteristic-zero eigenvalue. -/
theorem y_square_inequalities {y : K} (root : y^4-3*y^3+6*y+3=0) :
    0<‖y‖ ∧ ‖y‖^2 < 1 ∧ 1 < 3*‖y‖^2 := by
  obtain ⟨lt1,four⟩ := sixth_root_norm root
  have pos : 0 < ‖y‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro zero; rw [←zero] at four; norm_num at four
  have lt2 : ‖y‖^2<1 := pow_lt_one₀ pos.le lt1 (by decide)
  have diff := pow_lt_pow_right_of_lt_one₀ pos lt1 (show 2<4 by decide)
  exact ⟨pos,lt2, by linarith⟩

theorem norm_ne_one_nat {n : ℕ} (hd : ¬ 3∣n) : ‖(n:K)‖ = 1 :=
  (norm_nat n).trans ((Padic.norm_natCast_eq_one_iff (p:=3)).mpr
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hd))

theorem norm_of_three_divides {n : ℕ} (hd : 3∣n) : ‖(n:K)‖ ≤ 1/3 := by
  obtain ⟨t,rfl⟩ := hd
  rw [Nat.cast_mul,norm_mul,show ((3:ℕ):K)=3 by norm_num,norm_three]
  nlinarith [norm_nat_le t]

theorem choose_two_identity (n : ℕ) : 2*(n.choose 2) = n*(n-1) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose n 2
  norm_num [Nat.descFactorial,Nat.factorial] at eq
  nlinarith [eq]

theorem choose_two_residue {n : ℕ} (hn : 1≤n) : 3 ∣ n.choose 2 ↔ n%3 ≠ 2 := by
  have eq := choose_two_identity n
  have mod := congrArg (·%3) eq
  rw [Nat.mul_mod (2:ℕ), Nat.mul_mod n] at mod
  have em := Nat.mod_lt n (by decide : 0<3)
  have nm := Nat.mod_lt (n-1) (by decide : 0<3)
  have cm := Nat.mod_lt (n.choose 2) (by decide : 0<3)
  have shift : ((n-1)%3+1)%3 = n%3 := by omega
  rw [Nat.dvd_iff_mod_eq_zero]
  interval_cases h : n % 3 <;> interval_cases hh : (n-1)%3 <;> omega

theorem choose_four_div_six {n : ℕ} (hd : 3∣n) : 3 ∣ n.choose 4 := by
  obtain ⟨t,rfl⟩ := hd
  cases t with
  | zero => decide
  | succ a =>
    let n := 3*(a+1)
    have h := Nat.descFactorial_eq_factorial_mul_choose n 4
    norm_num [Nat.descFactorial,Nat.factorial] at h
    have e : 24*n.choose 4 = 9*(a*(n-2)*(n-1)*(a+1)) := by
      rw [←h, show n-3=3*a by dsimp [n]; omega]
      dsimp [n]; ring

    change 3∣n.choose 4
    omega

end FaulhaberSix

namespace FaulhaberSix

open Polynomial Finset OMA.S_mse_5049175
open scoped Polynomial

/-- Reversed normalized coefficients of the kth Bernoulli difference. -/
noncomputable def row (k : ℕ) (y : K) : K :=
  ∑ j ∈ range k, (k.choose j:K)*(bernoulli' j:K)*y^j

theorem bernoulli_unshift_reflect (k : ℕ) (w : K) :
    aeval (1+w) (Polynomial.bernoulli k) = (-1:K)^k * aeval (-w) (Polynomial.bernoulli k) := by
  have e := congrArg (aeval (-w) : ℚ[X] → K) (Polynomial.bernoulli_comp_one_sub_X k)
  simpa [aeval_comp] using e

/-- Reversal of the Bernoulli-power sum formula at a nonzero reciprocal. -/
theorem row_bernoulli {k : ℕ} (y : K) (hy : y≠0) (hk : 2≤k) :
    y^k * (aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:K)) = row k y := by
  rw [bernoulli_unshift_reflect]
  have full : y^k*((-1:K)^k*aeval (-y⁻¹) (Polynomial.bernoulli k)) =
      ∑ j ∈ range (k+1), (k.choose j:K)*(bernoulli' j:K)*y^j := by
    rw [Polynomial.bernoulli_def]
    simp only [map_sum, aeval_monomial, map_mul, map_natCast]
    rw [← mul_assoc, Finset.mul_sum, ← sum_range_reflect _ (k+1)]
    apply sum_congr rfl
    intro j hj
    have inside := mem_range_succ_iff.mp hj
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self inside, Nat.choose_symm inside]
    have e : y^k*(y⁻¹)^(k-j)=y^j := by
      rw [show k = j+(k-j) by omega]; simp [hy,pow_add]
    have signs : (-1:K)^k * (-1)^(k-j) = (-1:K)^j := by
      nth_rw 1 [show k=(k-j)+j by omega]
      rw [pow_add]; calc _ = ((-1:K)^(k-j)*(-1)^(k-j))*(-1)^j := by ring
                       _ = _ := by rw [← mul_pow]; simp
    rw [neg_pow, bernoulli'_eq_bernoulli]
    push_cast
    simp only [eq_ratCast]
    linear_combination ((bernoulli j:K)*(k.choose j:K)) *
      (e * ((-1:K)^k*(-1)^(k-j)) + y^j * signs)
  rw [mul_sub,full,Finset.sum_range_succ, row]
  simp [bernoulli_eq_bernoulli'_of_ne_one (by omega : k≠1),mul_comm]

theorem faulhaber_root_row {k : ℕ} (y : K) (hy : y≠0) (hk : 2≤k)
    (zero : aeval y⁻¹ (f (k-1)) = 0) : row k y = 0 := by
  have e := zero
  simp only [f, Polynomial.smul_eq_C_mul, map_mul, map_sub, aeval_comp, aeval_C, aeval_X, map_add, map_one, eq_ratCast] at e
  rw [Nat.sub_add_cancel (by omega : 1≤k), Polynomial.bernoulli_eval_zero] at e
  have nz : (1 / (((k-1:ℕ):ℚ)+1) : ℚ) ≠ 0 := by positivity
  have Z : aeval (1+y⁻¹) (Polynomial.bernoulli k) - (bernoulli k:K) = 0 := by
    have nzK : (((1 / (((k-1:ℕ):ℚ)+1) : ℚ):K)) ≠ 0 := by exact_mod_cast nz
    simpa only [mul_eq_zero, nzK, false_or, add_comm] using e
  rw [← row_bernoulli y hy hk, Z, mul_zero]

end FaulhaberSix

namespace FaulhaberSix
open Finset

noncomputable def term (n j : ℕ) (y : K) := (n.choose j:K)*(bernoulli' j:K)*y^j

private theorem b_one : ‖(bernoulli' 1:K)‖ = 1 := by
  rw [bernoulli'_one]; push_cast; simp [norm_two]

private theorem b_two : ‖(bernoulli' 2:K)‖ = 3 := by
  rw [bernoulli'_two]; push_cast
  rw [show (6:K)=3*2 by norm_num,norm_div,norm_one,norm_mul,norm_three,norm_two]
  norm_num

private theorem term_four {y : K} (root : y^4-3*y^3+6*y+3=0) (n : ℕ) :
    ‖term n 4 y‖ = ‖(n.choose 4:K)‖ := by
  rw [term,norm_mul,norm_mul,norm_pow,bernoulli_four_norm,(sixth_root_norm root).2]
  ring

private theorem term_two (n : ℕ) (y : K) :
    ‖term n 2 y‖ = ‖(n.choose 2:K)‖*3*‖y‖^2 := by
  rw [term,norm_mul,norm_mul,norm_pow,b_two]

private theorem term_one_lt {y : K} (root : y^4-3*y^3+6*y+3=0) (n : ℕ) :
    ‖term n 1 y‖ < 1 := by
  rw [term,norm_mul,norm_mul,pow_one,b_one,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _)).trans_lt (sixth_root_norm root).1

private theorem high_small {y : K} (root : y^4-3*y^3+6*y+3=0) (n j : ℕ) (hj : 5≤j) :
    ‖term n j y‖ < 1 := by
  have lo := pow_lt_pow_right_of_lt_one₀ (y_square_inequalities root).1 (sixth_root_norm root).1
    (show 4<j by omega)
  rw [(sixth_root_norm root).2] at lo
  rw [term,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (1:ℝ)*3*‖y‖^j := by
      gcongr
      · exact norm_nat_le _
      · exact bernoulli_prime_norm _
    _ < _ := by linarith

private theorem row_nonzero_zero {k : ℕ} {y : K} (root : y^4-3*y^3+6*y+3=0)
    (hk : 0<k) (h2 : 3 ∣ k.choose 2) (h4 : 4<k → 3∣k.choose 4) :
    row k y ≠ 0 := by
  change ∑ j ∈ range k, term k j y ≠ 0
  have zero : ‖term k 0 y‖=1 := by simp [term]
  apply nonzero_of_unique _ (mem_range.mpr hk) (by rw [zero]; norm_num)
  intro j inrange j0
  rw [zero]
  have idx := mem_range.mp inrange
  by_cases hi : 5≤j
  · exact high_small root k j hi
  interval_cases j
  · contradiction
  · exact term_one_lt root k
  · rw [term_two]
    have small := norm_of_three_divides h2
    have y2 := (y_square_inequalities root).2.1
    nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg ‖y‖)]
  · simp [term]
  · rw [term_four root]
    exact (norm_of_three_divides (h4 idx)).trans_lt (by norm_num)

private theorem row_nonzero_two {k : ℕ} {y : K} (root : y^4-3*y^3+6*y+3=0)
    (hk : 2 < k) (h2 : ¬3 ∣ k.choose 2) : row k y ≠ 0 := by
  change ∑ j ∈ range k, term k j y ≠ 0
  have large : 1 < ‖term k 2 y‖ := by
    rw [term_two,norm_ne_one_nat h2,one_mul]
    exact (y_square_inequalities root).2.2
  apply nonzero_of_unique _ (mem_range.mpr hk) (by linarith)
  intro j inrange neq
  apply lt_of_le_of_lt _ large
  by_cases hi : 5≤j
  · exact (high_small root k j hi).le
  interval_cases j
  · simp [term]
  · exact (term_one_lt root k).le
  · contradiction
  · simp [term]
  · rw [term_four root]; exact norm_nat_le _

/-- Uniform initial congruence restriction: a root of the sixth cofactor
can only be a root of a power sum of degree index k−1 with k≡1 mod 3. -/
theorem first_sieve {k : ℕ} (hk : 2<k) {y : K} (root : y^4-3*y^3+6*y+3=0)
    (zero : row k y = 0) : k%3=1 := by
  have small := Nat.mod_lt k (by decide : 0<3)
  have char2 := choose_two_residue (n:=k) (by omega)
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with eq | eq | eq
  · have div : 3∣k := Nat.dvd_iff_mod_eq_zero.mpr eq
    exact False.elim <| row_nonzero_zero root (by omega) (char2.mpr (by omega))
      (fun _ => choose_four_div_six div) zero
  · exact eq
  · exact False.elim <| row_nonzero_two root hk (by intro D; exact char2.mp D eq) zero

theorem fourth_row_nonzero {y : K} (root : y^4-3*y^3+6*y+3=0) : row 4 y ≠ 0 :=
  row_nonzero_zero root (by decide) (by decide) (by omega)

end FaulhaberSix

namespace FaulhaberSix
open Finset

noncomputable def deltaTerm (h j : ℕ) (y : K) : K :=
  (((h+7).choose j:K)-((7:ℕ).choose j:K))*(bernoulli' j:K)*y^j

theorem row_difference (h : ℕ) (y : K) :
    row (h+7) y - row 7 y = ∑ j ∈ range (h+7), deltaTerm h j y := by
  have extend : (∑ j ∈ range 7, ((7:ℕ).choose j:K)*(bernoulli' j:K)*y^j) =
      ∑ j ∈ range (h+7), ((7:ℕ).choose j:K)*(bernoulli' j:K)*y^j := by
    apply sum_subset (range_mono (by omega))
    intro j Hj notmem
    have low : 7≤j := by simpa using notmem
    rcases low.eq_or_lt with rfl | lt
    · simp [bernoulli'_eq_zero_of_odd (by decide : Odd 7) (by decide)]
    · simp [Nat.choose_eq_zero_of_lt lt]
  rw [row,row,extend,←sum_sub_distrib]
  exact sum_congr rfl (by intro j hj; unfold deltaTerm; ring)

theorem row_seven_zero {y : K} (root : y^4-3*y^3+6*y+3=0) : row 7 y = 0 := by
  have five : bernoulli' 5=0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have six : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ,Nat.choose,five]
  rw [row]
  norm_num [Finset.sum_range_succ,Nat.choose,five,six]
  linear_combination ((y^2+3*y+2)/6)*root

theorem row_comparison {h : ℕ} (hp : 0<h) (div : 3∣h) {y : K} (root : y^4-3*y^3+6*y+3=0) :
    row (h+7) y ≠ row 7 y := by
  have ph : 0 < ‖(h:K)‖ := norm_pos_iff.mpr (by exact_mod_cast hp.ne')
  have maxterm : ‖deltaTerm h 4 y‖ = 3*‖(h:K)‖ := by
    have q := four_difference_norm div
    simp only [Int.cast_natCast] at q
    rw [deltaTerm,norm_mul,norm_mul,norm_pow,q,bernoulli_four_norm,(sixth_root_norm root).2]
    ring
  apply sub_ne_zero.mp
  rw [row_difference]
  apply nonzero_of_unique _ (r:=4) (mem_range.mpr (by omega)) (by rw [maxterm]; positivity)
  intro j hj unequal
  rw [maxterm]
  by_cases hi : 5≤j
  · exact higher_term_strict root hp hi
  have low (t : ℕ) (tlt : t<3) :
      ‖(((h+7).choose t:K)-((7:ℕ).choose t:K))‖ ≤ ‖(h:K)‖ := by
    have b := choose_diff_norm h 7 t hp
    have flat : Nat.log 3 t = 0 := by interval_cases t <;> decide
    simpa only [Int.cast_natCast,flat,pow_zero,mul_one] using b
  interval_cases j
  · simp [deltaTerm]; positivity
  · have b := low 1 (by decide)
    have one : ‖(bernoulli' 1:K)‖ = 1 := by rw [bernoulli'_one]; push_cast; simp [norm_two]
    rw [deltaTerm,norm_mul,norm_mul,pow_one,one,mul_one]
    have q := (sixth_root_norm root).1
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt
      (by nlinarith [mul_lt_mul_of_pos_left q ph])
  · have b := low 2 (by decide)
    rw [deltaTerm,norm_mul,norm_mul,norm_pow]
    calc _ ≤ ‖(h:K)‖*3*‖y‖^2 := by
            gcongr
            exact bernoulli_prime_norm 2
         _ < _ := by
           have q := (y_square_inequalities root).2.1
           nlinarith [mul_lt_mul_of_pos_left q ph]
  · simp [deltaTerm]; positivity
  · contradiction

end FaulhaberSix

namespace FaulhaberSix

open Polynomial OMA.S_mse_5049175

/-- A root of the reciprocal sixth cofactor cannot annihilate any other
Bernoulli difference with index at least three. -/
theorem row_ne_zero {k : ℕ} (hk : 2<k) (hne : k≠7) {y : K}
    (root : y^4-3*y^3+6*y+3=0) : row k y ≠ 0 := by
  intro zero
  have res := first_sieve hk root zero
  by_cases small : k≤7
  · have : k=4 := by omega
    subst k
    exact fourth_row_nonzero root zero
  · let h := k-7
    have hp : 0<h := by dsimp [h]; omega
    have div : 3∣h := by rw [Nat.dvd_iff_mod_eq_zero]; dsimp [h]; omega
    exact row_comparison hp div root (by rw [show h+7=k by dsimp [h]; omega,zero,row_seven_zero root])

noncomputable def sixthFactor : ℚ[X] :=
  C 3 * (X*(X+1))^2 - C 3 * (X*(X+1)) + 1

/-- Working in the algebraic closure of the 3-adic numbers excludes every
possible common factor over the rationals. -/
theorem sixth_coprime (m : ℕ) (hm : 1 < m) (hne : m ≠ 6) : IsCoprime sixthFactor (f m) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ K sixthFactor (f m)).mpr
  intro x
  by_cases root : aeval x sixthFactor=0
  · right
    have h : 3*(x*(x+1))^2 - 3*(x*(x+1))+1 = 0 := by simpa [sixthFactor] using root
    have nz : x≠0 := by rintro rfl; norm_num at h
    have inv : (x⁻¹)^4-3*(x⁻¹)^3+6*x⁻¹+3=0 := by field_simp [nz]; linear_combination h
    intro zero
    have vanish := faulhaber_root_row (k:=m+1) x⁻¹ (inv_ne_zero nz) (by omega)
      (by simpa using zero)
    exact row_ne_zero (by omega) (by omega) inv vanish
  · exact Or.inl root

end FaulhaberSix

namespace FaulhaberSix
open Polynomial OMA.S_mse_5049175

theorem six_form : f 6 = C (1 / 42) * (X * (X + 1)) * (C 2 * X + 1) * sixthFactor := by
  apply Polynomial.funext
  intro x
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by decide +kernel
  have hb6 : _root_.bernoulli 6 = 1 / 42 := by decide +kernel
  norm_num [f, sixthFactor, Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_comp, Nat.choose, hb4, hb6]
  ring

/-- For every other exponent greater than one, only the three classical
rational roots can be shared with the sum of sixth powers. -/
theorem sixth_root_separation (m : ℕ) (hm : 1 < m) (hne : m ≠ 6) (z : ℂ)
    (root : ((f 6).map (algebraMap ℚ ℂ)).IsRoot z)
    (h₀ : z ≠ 0) (h₁ : z ≠ -1) (h₂ : z ≠ -1 / 2) :
    ((f m).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, six_form] at root
  rw [Polynomial.eval_map_algebraMap]
  have hz : z + 1 ≠ 0 := by intro e; apply h₁; linear_combination e
  have hd : 2 * z + 1 ≠ 0 := by intro e; apply h₂; linear_combination e / 2
  have hc : aeval z sixthFactor = 0 := by
    simpa [mul_eq_zero, h₀, hz, hd] using root
  exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mp
    (sixth_coprime m hm hne) z).resolve_left (not_ne_iff.mpr hc)

end FaulhaberSix

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hn
  let exceptional (k : ℕ) : Prop := ∃ z : ℂ, z ∉ ({0, -1, -1/2} : Set ℂ) ∧
    ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ ((f k).map (algebraMap ℚ ℂ)).IsRoot z
  obtain ⟨B, tail⟩ := Filter.eventually_atTop.mp
    (FaulhaberAsymptotics.eventual_common_roots n (by omega))
  let S := (Finset.range B).filter exceptional
  have members (k : ℕ) : k ∈ S ↔ exceptional k := by
    constructor
    · exact fun hk => (Finset.mem_filter.mp hk).2
    · intro hex
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hex⟩
      by_contra! h
      obtain ⟨z,hz,hnz,hkz⟩ := hex
      exact hz (by simpa using tail k h z hnz hkz)
  have small (m : ℕ) (hnBig : 5 < n) (hmBig : 5 < m) (hne : n ≠ m)
      (he : n = 6 ∨ n = 7 ∨ m = 6 ∨ m = 7) : m ∉ S := by
    intro hmS
    obtain ⟨z, hz, hnz, hmz⟩ := (members m).mp hmS
    have h0 : z ≠ 0 := fun e => hz (by simp [e])
    have h1 : z ≠ -1 := fun e => hz (by simp [e])
    have hhalf : z ≠ -(1:ℂ)/2 := fun e => hz (by simp [e])
    rcases he with rfl | rfl | rfl | rfl
    · exact FaulhaberSix.sixth_root_separation m (by omega) hne.symm z hnz h0 h1 hhalf hmz
    · exact FaulhaberSeven.seven_nonstandard_excluded m hmBig hne.symm hnz h0 h1 hmz
    · exact FaulhaberSix.sixth_root_separation n (by omega) hne z hmz h0 h1 hhalf hnz
    · exact FaulhaberSeven.seven_nonstandard_excluded n hnBig hne hmz h0 h1 hnz
  refine ⟨S, members, small, ?_⟩
  intro m hm outside
  apply FaulhaberComplexRootBridge.gcd_bound_of_complex_roots n m hn hm
  intro z hnz hmz
  by_contra h
  exact outside ((members m).mpr ⟨z, by simpa using h, hnz, hmz⟩)
