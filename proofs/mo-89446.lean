import OMAStatements.S_mo_89446
import Mathlib
open Real Finset Filter MeasureTheory
namespace AreaExample
private def f (k : ℕ) : ℕ := 4^k
private noncomputable def w (k : ℕ) : ℝ := (f k : ℝ) * (2 * π)
private noncomputable def A (g : ℝ → ℝ) (N : ℕ) (t : ℝ) := ∑ k ∈ range N, g (w k * t) / (2:ℝ)^k
private lemma cosInt (z : ℤ) : (∫ t in (0:ℝ)..1, cos (((z:ℝ)*(2*π))*t)) = if z = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hn : (z:ℝ)*(2*π) ≠ 0 := by exact mul_ne_zero (by exact_mod_cast h) (by positivity)
    rw [intervalIntegral.integral_comp_mul_left _ hn, integral_cos]
    simp [show sin ((z:ℝ)*(2*π)) = 0 by simpa using sin_int_mul_two_pi_sub 0 z]
private lemma orth (i j : ℕ) : (∫ t in (0:ℝ)..1, cos (w i*t)*cos (w j*t)) = if i=j then 1/2 else 0 := by
  let a : ℤ := f i
  let b : ℤ := f j
  have hp : a+b ≠ 0 := by dsimp [a,b,f]; positivity
  have hm : a-b=0 ↔ i=j := by simp [a,b,f,sub_eq_zero]
  have eqn (t : ℝ) : cos (w i*t)*cos (w j*t) = (cos ((((a+b:ℤ):ℝ)*(2*π))*t) + cos ((((a-b:ℤ):ℝ)*(2*π))*t))/2 := by
    dsimp [a,b,w]; push_cast
    rw [show ((f i:ℝ)+f j)*(2*π)*t = (f i:ℝ)*(2*π)*t + (f j:ℝ)*(2*π)*t by ring, show ((f i:ℝ)-f j)*(2*π)*t = (f i:ℝ)*(2*π)*t - (f j:ℝ)*(2*π)*t by ring, cos_add, cos_sub]; ring
  simp_rw [eqn]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), cosInt, cosInt, if_neg hp]
  simp [hm]; split <;> norm_num
private lemma powf (k : ℕ) : (f k : ℝ) = (2^k:ℝ)^2 := by rw [f,Nat.cast_pow,← pow_mul, Nat.mul_comm k 2,pow_mul]; norm_num
private lemma area (N : ℕ) : (∫ t in (0:ℝ)..1, A cos N t * deriv (A sin N) t) = N * π := by
  have hd (t : ℝ) : deriv (A sin N) t = ∑ j ∈ range N, cos (w j*t)*w j/2^j := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro j hj
    convert (((hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (w j))).div_const ((2:ℝ)^j)) using 1 <;> first | rfl | simp
  simp_rw [hd]
  unfold A
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  have row (i : ℕ) (hi : i ∈ range N) : (∫ t in (0:ℝ)..1, ∑ j ∈ range N, cos (w i*t)/2^i*(cos (w j*t)*w j/2^j)) = π := by
    rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
    have term (j : ℕ) : (∫ t in (0:ℝ)..1, cos (w i*t)/2^i*(cos (w j*t)*w j/2^j)) = if j=i then π else 0 := by
      simp_rw [show ∀ t:ℝ, cos (w i*t)/2^i*(cos (w j*t)*w j/2^j) = (w j/(2^i*2^j))*(cos (w i*t)*cos (w j*t)) by intro; ring]
      rw [intervalIntegral.integral_const_mul, orth]
      by_cases h : i=j
      · subst j; simp [w,powf]; field_simp
      · simp [h,Ne.symm h]
    simp_rw [term]; simp [hi]
  rw [sum_congr rfl row]; simp
private lemma bound (g : ℝ → ℝ) (hg : ∀ t, |g t| ≤ 1) (hl : ∀ t s, |g t-g s| ≤ |t-s|) (N : ℕ) (s t : ℝ) (hst : s ≤ t) (hone : t-s ≤ 1) : |A g N t-A g N s| ≤ (2*π+8)*√(t-s) := by
  rcases eq_or_lt_of_le hst with rfl|hst
  · simp
  let d := t-s
  have hd : 0 < d := sub_pos.mpr hst
  have hr : 0 < √d := Real.sqrt_pos.2 hd
  have hr1 : √d ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hone
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near (show 1 ≤ 1/√d by apply (le_div_iff₀ hr).2; linarith) (by norm_num : (1:ℝ)<2)
  have hmr := (le_div_iff₀ hr).1 hm
  have hmr' := (div_lt_iff₀ hr).1 hm'
  rw [pow_succ] at hmr'
  let u (k : ℕ) := |g (w k*t)-g (w k*s)| / (2:ℝ)^k
  have low (k : ℕ) : u k ≤ 2^k*(2*π*d) := by
    dsimp [u]; apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ |w k*t-w k*s| := hl _ _
      _ = _ := by rw [← mul_sub, abs_of_nonneg (mul_nonneg (by dsimp [w]; positivity) hd.le)]; dsimp [w,d]; rw [powf]; ring
  have high (k : ℕ) : u k ≤ 2/(2:ℝ)^k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [abs_sub (g (w k*t)) (g (w k*s)), hg (w k*t), hg (w k*s)]
  have hlow : ∑ k ∈ range m, u k ≤ 2^m*(2*π*d) := by
    calc
      _ ≤ _ := sum_le_sum fun k (_ : k ∈ range m) => low k
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := geom_sum_mul (2:ℝ) m; linarith
  have tail (l : ℕ) : (∑ k ∈ range l, 2/(2:ℝ)^(m+k)) + 4/(2:ℝ)^(m+l) = 4/(2:ℝ)^m := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, ← ih, Nat.add_succ, pow_succ (2:ℝ) (m+l)]; ring
  have hhigh : ∑ k ∈ range N, u (m+k) ≤ 4/(2:ℝ)^m := by
    calc
      _ ≤ _ := sum_le_sum fun k (_ : k ∈ range N) => high (m+k)
      _ ≤ _ := by linarith [tail N, show 0 ≤ 4/(2:ℝ)^(m+N) by positivity]
  calc
    _ = |∑ k ∈ range N, (g (w k*t)/2^k-g (w k*s)/2^k)| := by rw [sum_sub_distrib]; rfl
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ = ∑ k ∈ range N, u k := by simp [u,← sub_div,abs_div]
    _ ≤ ∑ k ∈ range (m+N), u k := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; dsimp [u]; positivity)
    _ ≤ _ := by
      rw [sum_range_add]; change _ ≤ (2*π+8)*√d
      have h₁ : 2^m * (2*π*d) ≤ 2*π*√d := by
        have hh := mul_le_mul_of_nonneg_right hmr (show 0 ≤ 2*π*√d by positivity)
        calc
          _ = 2^m*√d*(2*π*√d) := by nlinarith only [show 2^m*(2*π)*((√d)^2) = 2^m*(2*π)*d by rw [Real.sq_sqrt hd.le]]
          _ ≤ _ := by linarith only [hh]
      have h₂ : 4/(2:ℝ)^m ≤ 8*√d := by apply (div_le_iff₀ (by positivity)).2; linarith
      linarith
end AreaExample
open AreaExample
theorem OMA.solution : type_of% @OMA.S_mo_89446.main := by
  classical
  let X (g : ℝ → ℝ) (n : ℕ) (t : ℝ) := A g ((n+1)^2) t / (n+1:ℝ)
  refine ⟨X cos, X sin, ?_, ?_⟩
  · intro n
    refine ⟨by dsimp [X,A]; fun_prop, by dsimp [X,A]; fun_prop, ?_, ?_, ?_⟩
    · simp [X,A,w,cos_nat_mul_two_pi]
    · have hz (k : ℕ) : sin ((k:ℝ)*(2*π)) = 0 := by simpa using sin_int_mul_two_pi_sub 0 (k:ℤ)
      simp [X,A,w,hz]
    · dsimp [X]
      simp_rw [deriv_div_const, div_mul_div_comm]
      rw [intervalIntegral.integral_div, area]
      push_cast
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)+1)) (show 0 ≤ π-1 by linarith [pi_gt_three])]
  · intro ε hε
    obtain ⟨M,hM⟩ := exists_nat_gt (2*(2*π+8)/ε)
    filter_upwards [eventually_ge_atTop M] with n hn
    intro m t ht h0 h1
    have hc : (2*π+8)/((n:ℝ)+1) ≤ ε/2 := by
      have hh : (M:ℝ) ≤ n := by exact_mod_cast hn
      have hh' := (div_lt_iff₀ hε).1 hM
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hh hε.le]
    have step (g : ℝ → ℝ) (hg : ∀ z, |g z| ≤ 1) (hl : ∀ z v, |g z-g v| ≤ |z-v|) (i : ℕ) (hi : i ∈ range m) :
        (X g n (t (i+1))-X g n (t i))^2 ≤ (ε/2)^2*(t (i+1)-t i) := by
      have hst := ht (Nat.le_succ i)
      have hs := ht (Nat.zero_le i)
      have he := ht (show i+1 ≤ m by simpa using mem_range.mp hi)
      have hb := bound g hg hl ((n+1)^2) _ _ hst (by linarith)
      have hx : |X g n (t (i+1))-X g n (t i)| ≤ ε/2*√(t (i+1)-t i) := by
        dsimp [X]; rw [← sub_div,abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
        calc
          _ ≤ _ := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (n:ℝ)+1)
          _ = _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rwa [sq_abs,mul_pow,Real.sq_sqrt (sub_nonneg.2 hst)] at hh
    calc
      _ ≤ ∑ i ∈ range m, (2*(ε/2)^2*(t (i+1)-t i)) := sum_le_sum fun i hi => by linarith [step cos abs_cos_le_one abs_cos_sub_cos_le i hi, step sin abs_sin_le_one abs_sin_sub_sin_le i hi]
      _ ≤ _ := by rw [← mul_sum,sum_range_sub,h1,h0]; nlinarith [sq_nonneg ε]
