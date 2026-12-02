import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R1

-- Credit: @thesky1231
/-!
# Finite exceptional partners for each fixed Faulhaber polynomial

Starting from the normalized Bernoulli numbers, the Taylor convolution with the
exponential series yields the classical fixed-argument asymptotics of Bernoulli
polynomials (K. Dilcher, J. Approx. Theory 49 (1987), 321–330). We use it to
exclude every fixed non-half-integer point from sufficiently high power sums.
The integer and half-integer cases are handled by the exact unit-step recurrence.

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
  refine ⟨S, members, ?_⟩
  intro m hm outside
  apply FaulhaberComplexRootBridge.gcd_bound_of_complex_roots n m hn hm
  intro z hnz hmz
  by_contra h
  exact outside ((members m).mpr ⟨z, by simpa using h, hnz, hmz⟩)
