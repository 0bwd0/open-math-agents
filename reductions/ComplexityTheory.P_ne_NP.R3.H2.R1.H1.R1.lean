import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H2_R1
import Mathlib

-- Credit: @NotoriousPyro

/-!
The anti-checker proof separates score construction, one greedy round,
round iteration, and the auxiliary majority and comparison circuits.
-/

/- Tensor powers turn a small relative separation into a constant factor. -/

namespace OMA.GapCountingAmplification

theorem power_separation (k copies : ℕ) (hk : 0 < k) (small large : ℚ)
    (hs : 0 ≤ small) (separated : (1+1/(k : ℚ))*small ≤ large) :
    2^copies*small^(copies*k) ≤ large^(copies*k) := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have invNonneg : (0 : ℚ) ≤ 1/(k : ℚ) := by positivity
  have bernoulli : (1 : ℚ) + (k : ℚ)*(1/(k : ℚ)) ≤ (1+1/(k : ℚ))^k :=
    one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ 1/(k : ℚ)) k
  have factor : (2 : ℚ) ≤ (1+1/(k : ℚ))^k := by
    rw [show (k : ℚ)*(1/(k : ℚ)) = 1 by field_simp] at bernoulli
    norm_num at bernoulli ⊢
    exact bernoulli
  have powered := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ 2) factor copies
  rw [← pow_mul, Nat.mul_comm k] at powered
  have width : (1+1/(k : ℚ))*small ≥ 0 := mul_nonneg (by linarith) hs
  have largePower := pow_le_pow_left₀ width separated (copies*k)
  rw [mul_pow] at largePower
  exact (mul_le_mul_of_nonneg_right powered (pow_nonneg hs _)).trans largePower

/-- Dyadic bucket widths separate small and large expected occupancies. -/
theorem bucket_width (a b : ℕ) (ha : 0 < a) (gap : 16*a ≤ b) :
    ∃ k : ℕ, 4*a ≤ 2^k ∧ 2*2^k ≤ b := by
  have growing (j : ℕ) : j ≤ (2 : ℕ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : 0 < (2 : ℕ)^j := by positivity
      rw [pow_succ]
      omega
  have existsK : ∃ k : ℕ, 4*a ≤ (2 : ℕ)^k := ⟨4*a, growing _⟩
  classical
  let k := Nat.find existsK
  have upper : 4*a ≤ (2 : ℕ)^k := Nat.find_spec existsK
  have kpos : 0 < k := by
    by_contra! h
    have kz : k = 0 := by omega
    rw [kz, pow_zero] at upper
    omega
  refine ⟨k,upper,?_⟩
  have prev : (2 : ℕ)^(k-1) < 4*a :=
    Nat.lt_of_not_ge (Nat.find_min existsK (by omega : k-1 < k))
  have expand : (2 : ℕ)^k = 2^(k-1)*2 := by
    calc
      (2 : ℕ)^k = 2^((k-1)+1) := by rw [show k-1+1 = k by omega]
      _ = _ := pow_succ _ _
  rw [expand]
  omega

end OMA.GapCountingAmplification

/- Finite survivor cutoff from multiplicative contraction at each greedy round. -/

namespace OMA.GapAnticheckerCutoff

/-- A block of `b` contractions with fractional decrease `1/b` at least halves the count. -/
theorem half_per_block (b : ℕ) (hb : 0 < b) :
    (1 - 1/(b : ℚ))^b ≤ (1/2 : ℚ) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hbone : (1 : ℚ) ≤ b := by exact_mod_cast hb
  let r : ℚ := 1/(b : ℚ)
  have hr : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_iff₀ hbq).mpr (by simpa using hbone)
  have hfactor : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have bound (k : ℕ) : (1-r)^k * (1+(k : ℚ)*r) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have increment : (1-r)*(1+((k+1 : ℕ) : ℚ)*r) ≤ 1+(k : ℚ)*r := by
        push_cast
        have h : 0 ≤ ((k : ℚ)+1)*r^2 := by positivity
        nlinarith
      calc
        (1-r)^(k+1)*(1+((k+1 : ℕ) : ℚ)*r) =
            (1-r)^k*((1-r)*(1+((k+1 : ℕ) : ℚ)*r)) := by rw [pow_succ]; ring
        _ ≤ (1-r)^k*(1+(k : ℚ)*r) := mul_le_mul_of_nonneg_left increment (pow_nonneg hfactor _)
        _ ≤ 1 := ih
  have base : (b : ℚ)*r = 1 := by
    dsimp [r]
    field_simp
  have atBlock := bound b
  rw [base] at atBlock
  change (1-r)^b ≤ _
  linarith

private theorem decay_prefix (count : ℕ → ℕ) (factor : ℚ) (hfactor : 0 ≤ factor)
    (rounds : ℕ) (each : ∀ i < rounds, (count (i+1) : ℚ) ≤ factor * (count i : ℚ)) :
    (count rounds : ℚ) ≤ factor^rounds * (count 0 : ℚ) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    calc
      (count (rounds+1) : ℚ) ≤ factor * (count rounds : ℚ) := each rounds (by omega)
      _ ≤ factor * (factor^rounds * (count 0 : ℚ)) :=
        mul_le_mul_of_nonneg_left (ih (fun i hi => each i (by omega))) hfactor
      _ = factor^(rounds+1) * (count 0 : ℚ) := by rw [pow_succ']; ring

/-- Once the initial count fits within `2^W`, at most `b*(W+1)` rounds suffice
to reach the cutoff. Each round above the cutoff contracts by `1-1/b`. -/
theorem reaches_cutoff (count : ℕ → ℕ) (b W cutoff : ℕ) (hb : 0 < b)
    (initial : count 0 ≤ 2^W) (monotoneDown : Antitone count)
    (contract : ∀ i, cutoff < count i →
      (count (i+1) : ℚ) ≤ (1 - 1/(b : ℚ))*(count i : ℚ)) :
    count (b*(W+1)) ≤ cutoff := by
  by_contra! late
  let factor : ℚ := 1 - 1/(b : ℚ)
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hbone : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hfactor : 0 ≤ factor := sub_nonneg.mpr ((div_le_iff₀ hbq).mpr (by simpa using hbone))
  have each : ∀ i < b*(W+1), (count (i+1) : ℚ) ≤ factor*(count i : ℚ) := by
    intro i hi
    exact contract i (late.trans_le (monotoneDown hi.le))
  have decayed := decay_prefix count factor hfactor (b*(W+1)) each
  have start : (count 0 : ℚ) ≤ (2 : ℚ)^W := by exact_mod_cast initial
  have half := half_per_block b hb
  have blockPow : factor^(b*(W+1)) ≤ (1/2 : ℚ)^(W+1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hfactor b) half (W+1)
  have small : (count (b*(W+1)) : ℚ) ≤ 1/2 := by
    calc
      _ ≤ factor^(b*(W+1)) * (count 0 : ℚ) := decayed
      _ ≤ (1/2 : ℚ)^(W+1) * (2 : ℚ)^W :=
        mul_le_mul blockPow start (by positivity) (by positivity)
      _ = 1/2 := by
        rw [pow_succ', mul_assoc, ← mul_pow]
        norm_num
  have positiveCount : 1 ≤ count (b*(W+1)) := by omega
  have positiveCast : (1 : ℚ) ≤ count (b*(W+1)) := by exact_mod_cast positiveCount
  linarith

/-- The anti-checker uses fractional decrease `1/(4n)` and can stop at any
cutoff after at most `4*n*(W+1)` rounds. -/
theorem antiChecker_cutoff (count : ℕ → ℕ) (n W cutoff : ℕ) (hn : 0 < n)
    (initial : count 0 ≤ 2^W) (monotoneDown : Antitone count)
    (contract : ∀ i, cutoff < count i →
      (count (i+1) : ℚ) ≤ (1 - 1/(4*(n : ℚ)))*(count i : ℚ)) :
    count (4*n*(W+1)) ≤ cutoff := by
  apply reaches_cutoff count (4*n) W cutoff (by omega) initial monotoneDown
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using contract

/-- Spending additional rounds preserves the bound. -/
theorem antiChecker_cutoff_after (count : ℕ → ℕ) (n W cutoff rounds : ℕ) (hn : 0 < n)
    (initial : count 0 ≤ 2^W) (monotoneDown : Antitone count)
    (contract : ∀ i, cutoff < count i →
      (count (i+1) : ℚ) ≤ (1 - 1/(4*(n : ℚ)))*(count i : ℚ))
    (enoughRounds : 4*n*(W+1) ≤ rounds) :
    count rounds ≤ cutoff :=
  (monotoneDown enoughRounds).trans (antiChecker_cutoff count n W cutoff hn initial monotoneDown contract)

/-- The scaled anti-checker budget pays for contraction and the final list of survivors.
For each fixed `q`, the bound applies once `m ≥ max 1 q`. -/
theorem scaled_round_budget (q m W : ℕ) (hm : 0 < m) (hq : q ≤ m) (hW : W ≤ 2^(3*m)) :
    4*(q*m)*(W+1) + (q*m)^3 ≤ 2^(10*m) := by
  have mExp (j : ℕ) : j ≤ (2 : ℕ)^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      have h : 0 < (2 : ℕ)^j := by positivity
      rw [pow_succ]
      omega
  have powLe {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
    Nat.pow_le_pow_right (by decide) h
  have nExp : q*m ≤ (2 : ℕ)^(2*m) := by
    calc
      q*m ≤ 2^m*2^m := Nat.mul_le_mul (hq.trans (mExp m)) (mExp m)
      _ = 2^(2*m) := by rw [← pow_add, Nat.two_mul]
  have wExp : W+1 ≤ (2 : ℕ)^(4*m) := by
    have positive : 0 < (2 : ℕ)^(3*m) := by positivity
    calc
      W+1 ≤ 2^(3*m)*2 := by omega
      _ = 2^(3*m+1) := (pow_succ _ _).symm
      _ ≤ 2^(4*m) := powLe (by omega)
  have hFour : (4 : ℕ) ≤ 2^(2*m) := (by decide : (4 : ℕ) ≤ 2^2).trans (powLe (by omega))
  have rounds : 4*(q*m)*(W+1) ≤ (2 : ℕ)^(8*m) := by
    calc
      _ ≤ (2^(2*m)*2^(2*m))*2^(4*m) := Nat.mul_le_mul (Nat.mul_le_mul hFour nExp) wExp
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have list : (q*m)^3 ≤ (2 : ℕ)^(8*m) := by
    calc
      _ ≤ (2^(2*m))^3 := Nat.pow_le_pow_left nExp _
      _ = 2^(6*m) := by rw [← pow_mul]; congr 1; omega
      _ ≤ _ := powLe (by omega)
  calc
    _ ≤ 2^(8*m)*2 := by omega
    _ = 2^(8*m+1) := (pow_succ _ _).symm
    _ ≤ _ := powLe (by omega)

end OMA.GapAnticheckerCutoff

/- Fixed reciprocal arity parameters leave room for polynomial gate overhead. -/

namespace OMA.GapAnticheckerBudget

open Filter
open scoped Topology

theorem eventually_mul_pow_le_exp (c d : ℕ) :
    ∀ᶠ m : ℕ in atTop, c*m^d ≤ 2^m := by
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hs : Tendsto (fun m : ℕ => a * (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_exp_div_pow_atTop d).comp hs).eventually_ge_atTop ((c : ℝ)/a^d)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := (le_div_iff₀ (pow_pos (mul_pos ha hmpos) d)).mp hm
  change (c : ℝ)/a^d * (a * (m : ℝ))^d ≤ Real.exp (a * (m : ℝ)) at hp
  rw [mul_comm a (m : ℝ), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    mul_pow] at hp
  have haPow : a^d ≠ 0 := pow_ne_zero _ ha.ne'
  have cancel : (c : ℝ)/a^d * ((m : ℝ)^d * a^d) = (c : ℝ)*(m : ℝ)^d := by
    field_simp
  rw [cancel] at hp
  exact_mod_cast hp

theorem eventually_arity_overhead (q c d : ℕ) :
    ∀ᶠ m : ℕ in atTop, c*(q*m+1)^d ≤ 2^m := by
  filter_upwards [eventually_mul_pow_le_exp (c*(q+1)^d) d, eventually_ge_atTop (1 : ℕ)]
    with m hb hm
  have grow : q*m+1 ≤ (q+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    c*(q*m+1)^d ≤ c*((q+1)*m)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _)
    _ = (c*(q+1)^d)*m^d := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^m := hb

theorem eventually_majority_budget (q c d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      (q*m)*(2^m/(10*(q*m))) + c*(q*m+1)^d ≤ 2^m := by
  filter_upwards [eventually_arity_overhead q (2*c) d] with m hb
  have small : (2^m/(10*(q*m)))*(10*(q*m)) ≤ 2^m := Nat.div_mul_le_self _ _
  have hs : 10*((q*m)*(2^m/(10*(q*m)))) ≤ 2^m := by
    convert small using 1 <;> ring
  rw [Nat.mul_assoc] at hb
  omega

theorem eventually_witness_width (q : ℕ) :
    ∀ᶠ m : ℕ in atTop, q*m+3 ≤ 2^(m-1) := by
  filter_upwards [eventually_arity_overhead q 6 1, eventually_ge_atTop (1 : ℕ)]
    with m hb hm
  simp only [pow_one] at hb
  rw [show (2 : ℕ)^m = 2^(m-1)*2 by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ]] at hb
  omega

end OMA.GapAnticheckerBudget

/- Query counts and sizes fit in a fixed exponential of the reciprocal parameter. -/

namespace OMA.GapHashResourceBounds

private theorem exp_mono {i j : ℕ} (h : i ≤ j) : (2 : ℕ)^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) h

theorem frame_bound (n s t m : ℕ) (hm : 0 < m)
    (hn : n ≤ 2^m) (hs : s ≤ 2^m) (ht : t ≤ 2^(10*m)) :
    n+s+t+3+t*(n+1) ≤ 2^(15*m) := by
  let E := (2 : ℕ)^m
  let T := (2 : ℕ)^(10*m)
  let B := (2 : ℕ)^(12*m)
  have e : 2 ≤ E := by exact exp_mono (by omega : 1 ≤ m)
  have eb : E ≤ B := exp_mono (by omega)
  have tb : T ≤ B := exp_mono (by omega)
  have tb' : T * (2*E) ≤ B := by
    dsimp [T,E,B]
    rw [← mul_assoc, ← pow_succ, ← pow_add]
    exact exp_mono (by omega)
  have term : t*(n+1) ≤ B := (Nat.mul_le_mul ht (by omega : n+1 ≤ 2*E)).trans tb'
  have e3 : 3 ≤ B := exp_mono (by omega : 2 ≤ 12*m) |>.trans' (by decide)
  have total : n+s+t+3+t*(n+1) ≤ 8*B := by omega
  apply total.trans
  calc
    8*B = (2 : ℕ)^(3+12*m) := by rw [pow_add]; rfl
    _ ≤ _ := exp_mono (by omega)

theorem tensor_width_bound (n W m : ℕ) (hm : 0 < m)
    (hn : n ≤ 2^m) (hW : W ≤ 2^(3*m)) :
    W*(40*n) ≤ 2^(10*m) := by
  calc
    W*(40*n) ≤ 2^(3*m)*(2^6*2^m) := Nat.mul_le_mul hW (Nat.mul_le_mul (by decide) hn)
    _ = (2 : ℕ)^(3*m+(6+m)) := by rw [pow_add, pow_add (2 : ℕ) 6 m]
    _ ≤ _ := exp_mono (by omega)

theorem query_size_bound (M W count Q buckets m : ℕ) (hm : 0 < m)
    (hM : M ≤ 2^(15*m)) (hW : W ≤ 2^(10*m)) (hc : count ≤ 2^(10*m))
    (hQ : Q ≤ 2^(10*m)) (hk : buckets ≤ Q+2) :
    2*M+2*W+2*count+2*buckets+4 + buckets*(2*Q+2) ≤ 2^(26*m) := by
  have Qbig : 2 ≤ (2 : ℕ)^(10*m) := exp_mono (by omega : 1 ≤ 10*m)
  have larger : (2 : ℕ)^(10*m) ≤ 2^(15*m) := exp_mono (by omega)
  have K : buckets ≤ 2*((2 : ℕ)^(10*m)) := by omega
  have rows : buckets*(2*Q+2) ≤ (2 : ℕ)^(23*m) := by
    calc
      _ ≤ (2 * (2:ℕ)^(10*m)) * (4 * (2:ℕ)^(10*m)) :=
        Nat.mul_le_mul K (by omega)
      _ = (2 : ℕ)^(3+20*m) := by
        rw [pow_add, show 20*m = (10*m)+(10*m) by omega, pow_add]
        ring
      _ ≤ _ := exp_mono (by omega)
  have L : (2 : ℕ)^(15*m) ≤ 2^(23*m) := exp_mono (by omega)
  have header : 2*M+2*W+2*count+2*buckets+4 ≤ (2 : ℕ)^(19*m) := by
    have h := exp_mono (by omega : 4+15*m ≤ 19*m)
    rw [pow_add] at h
    norm_num at h
    omega
  have L' : (2 : ℕ)^(19*m) ≤ 2^(23*m) := exp_mono (by omega)
  have sum : 2*M+2*W+2*count+2*buckets+4 + buckets*(2*Q+2) ≤ 2*2^(23*m) := by omega
  apply sum.trans
  rw [← pow_succ']
  exact exp_mono (by omega)

theorem sample_panel_bound (M Q m : ℕ) (hm : 0 < m)
    (hM : M ≤ 2^(15*m)) (hQ : Q ≤ 2^(10*m)) :
    (18*(M+1))*(Q+3) ≤ 2^(32*m) := by
  have Mplus : M+1 ≤ 2^(16*m) := by
    have h := exp_mono (by omega : 15*m+1 ≤ 16*m)
    have p : 0 < (2 : ℕ)^(15*m) := by positivity
    rw [pow_succ'] at h
    omega
  have Qplus : Q+3 ≤ 2^(11*m) := by
    have h := exp_mono (by omega : 10*m+1 ≤ 11*m)
    have p := exp_mono (by omega : 2 ≤ 10*m)
    norm_num at p
    rw [pow_succ'] at h
    omega
  have samples : 18*(M+1) ≤ 2^(21*m) := by
    calc
      _ ≤ 2^5 * 2^(16*m) := Nat.mul_le_mul (by decide) Mplus
      _ = (2 : ℕ)^(5+16*m) := (pow_add _ _ _).symm
      _ ≤ _ := exp_mono (by omega)
  calc
    _ ≤ 2^(21*m)*2^(11*m) := Nat.mul_le_mul samples Qplus
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem absorb_polynomial (A d x a m : ℕ) (hm : 0 < m)
    (hx : x ≤ 2^(a*m)) : A*(x+1)^d ≤ 2^((A+(a+1)*d)*m) := by
  have exp_upper (j : ℕ) : j ≤ (2 : ℕ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have p : 0 < (2 : ℕ)^j := by positivity
      rw [pow_succ']
      omega
  have aBound : A ≤ 2^(A*m) :=
    (exp_upper A).trans (exp_mono (by simpa using Nat.mul_le_mul_left A (show 1 ≤ m by omega)))
  have xBound : x+1 ≤ 2^((a+1)*m) := by
    have h := exp_mono (by rw [Nat.add_mul,Nat.one_mul]; omega : a*m+1 ≤ (a+1)*m)
    have p : 0 < (2 : ℕ)^(a*m) := by positivity
    rw [pow_succ'] at h
    omega
  calc
    _ ≤ 2^(A*m) * (2^((a+1)*m))^d := Nat.mul_le_mul aBound (Nat.pow_le_pow_left xBound d)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring

theorem score_width_bound (Q m : ℕ) (hm : 0 < m) (hq : Q ≤ 2^(10*m)) :
    Q+3 ≤ 2^(11*m) ∧ 2*(Q+3) ≤ 2^(12*m) := by
  have h1 := exp_mono (by omega : 2 ≤ 10*m)
  norm_num at h1
  have h2 := exp_mono (by omega : 10*m+1 ≤ 11*m)
  rw [pow_succ'] at h2
  have b : Q+3 ≤ 2^(11*m) := by omega
  refine ⟨b,?_⟩
  have h3 := exp_mono (by omega : 11*m+1 ≤ 12*m)
  rw [pow_succ'] at h3
  omega

theorem round_gate_bound (m n B score compare a b : ℕ) (hm : 0 < m)
    (hn : n ≤ 2^m) (hB : B ≤ 2^(11*m)) (hs : score ≤ 2^(a*m)) (hc : compare ≤ 2^(b*m)) :
    B*score + (compare+3*(B+(n+1))) ≤ 2^((a+b+18)*m) := by
  let K := (2 : ℕ)^((a+b+16)*m)
  have cap (i : ℕ) (h : i ≤ a+b+16) : (2 : ℕ)^(i*m) ≤ K :=
    exp_mono (Nat.mul_le_mul_right m h)
  have hMain : B*score ≤ K := by
    calc
      _ ≤ 2^(11*m)*2^(a*m) := Nat.mul_le_mul hB hs
      _ = (2 : ℕ)^((11+a)*m) := by rw [Nat.add_mul,pow_add]
      _ ≤ _ := cap (11+a) (by omega)
  have hCompare : compare ≤ K := hc.trans (cap b (by omega))
  have hn' : n ≤ (2 : ℕ)^(11*m) := hn.trans (exp_mono (by omega))
  have p : 1 ≤ (2 : ℕ)^(11*m) := Nat.succ_le_of_lt (by positivity)
  have hMux : 3*(B+(n+1)) ≤ K := by
    calc
      _ ≤ 16*(2 : ℕ)^(11*m) := by omega
      _ = (2 : ℕ)^(4+11*m) := by rw [pow_add]; rfl
      _ ≤ _ := exp_mono (calc
        4+11*m ≤ 16*m := by omega
        _ ≤ (a+b+16)*m := Nat.mul_le_mul_right m (by omega))
  have budget : B*score + (compare+3*(B+(n+1))) ≤ 4*K := by omega
  apply budget.trans
  calc
    4*K = (2 : ℕ)^(2+(a+b+16)*m) := by rw [pow_add]; rfl
    _ ≤ _ := exp_mono (calc
      2+(a+b+16)*m ≤ (a+b+16)*m+2*m := by omega
      _ = (a+b+18)*m := by ring)

theorem total_gate_bound (m n a : ℕ) (hm : 0 < m) :
    2+2^(10*m)*(2^n*2^(a*m)) ≤ 2^(n+(a+12)*m) := by
  let E := (2 : ℕ)^(n+(a+10)*m)
  have he : 2 ≤ E := exp_mono (by
    change 1 ≤ n+(a+10)*m
    rw [Nat.add_mul]
    omega)
  have e : 2^(10*m)*((2 : ℕ)^n*2^(a*m)) = E := by
    rw [← pow_add,← pow_add]
    dsimp [E]
    rw [Nat.add_mul]
    congr 1
    omega
  rw [e]
  calc
    2+E ≤ 2*E := by omega
    _ = (2 : ℕ)^(n+(a+10)*m+1) := by rw [pow_succ']
    _ ≤ _ := exp_mono (calc
      n+(a+10)*m+1 ≤ n+(a+10)*m+2*m := by omega
      _ = n+(a+12)*m := by ring)

end OMA.GapHashResourceBounds

/- Finite sampling statements expressed without circuit-specific declarations. -/

namespace OMA.GapAntiPureSampling

open Finset

theorem agreement {X D : Type} [Fintype X] [Fintype D] [DecidableEq D] [Nonempty D]
    (n : ℕ) (large : 16 ≤ n) (inputs : Fintype.card X ≤ 2^n)
    (eval : D → X → Bool) (target : X → Bool)
    (rare : ∀ x, (2*n)*((univ : Finset D).filter (fun d => eval d x ≠ target x)).card <
      Fintype.card D) :
    ∃ sample : Fin n → D, ∀ x,
      n < 2*((univ : Finset (Fin n)).filter (fun j => eval (sample j) x = target x)).card := by
  classical
  let bad := fun x => (univ : Finset D).filter (fun d => eval d x ≠ target x)
  let choices (x : X) (slots : Finset (Fin n)) (i : Fin n) :=
    if i ∈ slots then bad x else univ
  let forced (x : X) (slots : Finset (Fin n)) : Finset (Fin n → D) :=
    univ.filter (fun sample => ∀ i, sample i ∈ choices x slots i)
  have cardForced (x : X) (slots : Finset (Fin n)) :
      (forced x slots).card = (bad x).card^slots.card * Fintype.card D^(n-slots.card) := by
    let e : {s // s ∈ forced x slots} ≃ (∀ i : Fin n, {d // d ∈ choices x slots i}) :=
      { toFun := fun s i => ⟨s.1 i,(mem_filter.mp s.2).2 i⟩
        invFun := fun f => ⟨fun i => (f i).1,mem_filter.mpr ⟨mem_univ _,fun i => (f i).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_pi]
    simp only [Fintype.card_coe]
    have size (i : Fin n) : (choices x slots i).card =
        if i ∈ slots then (bad x).card else Fintype.card D := by
      by_cases h : i ∈ slots <;> simp [choices,h]
    simp only [size,Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff,Finset.prod_const]
    change _ * Fintype.card D^(slotsᶜ.card) = _
    rw [Finset.card_compl,Fintype.card_fin]
  let k := (n+1)/2
  let casesAll : Finset (X × Finset (Fin n)) :=
    (univ : Finset X) ×ˢ (univ : Finset (Fin n)).powersetCard k
  let excluded := casesAll.biUnion (fun p => forced p.1 p.2)
  have casesBound : casesAll.card ≤ 2^(2*n) := by
    have subsets : (univ : Finset (Fin n)).powersetCard k ⊆
        (univ : Finset (Fin n)).powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    have groups := card_le_card subsets
    rw [card_powerset,card_univ,Fintype.card_fin] at groups
    dsimp [casesAll]
    rw [card_product,card_univ,Nat.two_mul,pow_add]
    exact Nat.mul_le_mul inputs groups
  have individual (p : X × Finset (Fin n)) (h : p ∈ casesAll) :
      32^k*(forced p.1 p.2).card ≤ Fintype.card D^n := by
    have ks : p.2.card = k := (mem_powersetCard.mp (mem_product.mp h).2).2
    have kN : p.2.card ≤ n := by simpa using card_le_univ p.2
    have bound : 32*(bad p.1).card ≤ Fintype.card D :=
      (Nat.mul_le_mul_right _ (show 32 ≤ 2*n by omega)).trans (rare p.1).le
    rw [← ks,cardForced,← Nat.mul_assoc,← mul_pow]
    calc
      _ ≤ Fintype.card D^p.2.card * Fintype.card D^(n-p.2.card) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound _)
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le kN]
  have bound : 32^k*excluded.card ≤ 2^(2*n)*Fintype.card D^n := by
    calc
      _ ≤ 32^k * (∑ p ∈ casesAll,(forced p.1 p.2).card) :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ casesAll,32^k*(forced p.1 p.2).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ casesAll,Fintype.card D^n := Finset.sum_le_sum individual
      _ = casesAll.card*Fintype.card D^n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ casesBound
  have extra : (2 : ℕ)^(2*n) < 32^k := by
    change (2 : ℕ)^(2*n) < ((2 : ℕ)^5)^k
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [k]
    omega
  have missing : excluded.card < Fintype.card (Fin n → D) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_left (bound.trans_lt (Nat.mul_lt_mul_of_pos_right
      extra (Nat.pow_pos Fintype.card_pos)))
  obtain ⟨sample,outside⟩ : ∃ sample : Fin n → D, sample ∉ excluded := by
    by_contra! all
    rw [eq_univ_of_forall all,card_univ] at missing
    exact (lt_irrefl _) missing
  refine ⟨sample,fun x => ?_⟩
  let wrong := (univ : Finset (Fin n)).filter (fun i => eval (sample i) x ≠ target x)
  have counts := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => eval (sample i) x = target x)
  rw [card_univ,Fintype.card_fin] at counts
  by_contra! short
  have enough : k ≤ wrong.card := by dsimp [k,wrong]; omega
  obtain ⟨slots,inWrong,size⟩ := exists_subset_card_eq enough
  apply outside
  apply mem_biUnion.mpr
  refine ⟨(x,slots),mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩,?_⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun i => ?_⟩
  by_cases hi : i ∈ slots
  · have h := (mem_filter.mp (inWrong hi)).2
    simp [choices,hi,bad,h]
  · simp [choices,hi]

theorem majority_value {n : ℕ} (votes : Fin n → Bool) (target : Bool)
    (strict : n < 2*((univ : Finset (Fin n)).filter (fun i => votes i = target)).card) :
    decide (n/2 < ((List.ofFn votes).filter id).length) = target := by
  classical
  have sized : ((List.ofFn votes).filter id).length =
      ((univ : Finset (Fin n)).filter (fun i => votes i = true)).card := by
    rw [List.ofFn_eq_map,List.filter_map,List.length_map]
    simp only [Finset.card,Finset.filter_val,Fin.univ_def,Multiset.filter_coe,
      Multiset.coe_card,Bool.decide_eq_true]
    rfl
  rw [sized]
  cases target with
  | true => exact decide_eq_true (by omega)
  | false =>
    have counts := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => votes i = true)
    rw [card_univ,Fintype.card_fin] at counts
    have eq : ((univ : Finset (Fin n)).filter (fun i => ¬ votes i = true)) =
        univ.filter (fun i => votes i = false) := by
      ext i
      cases votes i <;> simp
    rw [eq] at counts
    exact decide_eq_false (by omega)

theorem shrink {X D C : Type} [Fintype X] (n : ℕ) (large : 16 ≤ n)
    (inputs : Fintype.card X ≤ 2^n) (old : Finset D) (alive : old.Nonempty)
    (decode : D → Option C) (valid : C → Prop)
    (eval : C → X → Bool) (target : X → Bool) (next : X → Finset D)
    (supported : ∀ w ∈ old, ∃ c, decode w = some c ∧ valid c)
    (step : ∀ x w, w ∈ next x ↔ w ∈ old ∧ ∃ c, decode w = some c ∧ eval c x = target x)
    (hard : ∀ votes : Fin n → C, (∀ j, valid (votes j)) →
      ∃ x, 2*((univ : Finset (Fin n)).filter (fun j => eval (votes j) x = target x)).card ≤ n) :
    ∃ x, ((next x).card : ℚ) ≤ (1-1/(2*(n : ℚ)))*(old.card : ℚ) := by
  classical
  letI : Nonempty ↥old := ⟨⟨alive.choose,alive.choose_spec⟩⟩
  let get (w : ↥old) := Classical.choose (supported w.1 w.2)
  have getSpec (w : ↥old) : decode w.1 = some (get w) ∧ valid (get w) :=
    Classical.choose_spec (supported w.1 w.2)
  let hits (x : X) := (univ : Finset ↥old).filter (fun d => eval (get d) x = target x)
  let misses (x : X) := (univ : Finset ↥old).filter (fun d => eval (get d) x ≠ target x)
  have failing : ∃ x, old.card ≤ (2*n)*(misses x).card := by
    by_contra! no
    have rare (x : X) : (2*n)*(misses x).card < Fintype.card ↥old := by
      rw [Fintype.card_coe]
      exact no x
    obtain ⟨sample,works⟩ := agreement (D := ↥old) n large inputs
      (fun w => eval (get w)) target rare
    obtain ⟨x,limit⟩ := hard (fun j => get (sample j)) (fun j => (getSpec _).2)
    exact (not_lt_of_ge limit) (works x)
  obtain ⟨x,hx⟩ := failing
  have map : (hits x).map ⟨Subtype.val,Subtype.val_injective⟩ = next x := by
    ext w
    rw [mem_map,step]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d.2,get d,(getSpec d).1,(mem_filter.mp hd).2⟩
    · rintro ⟨hw,c,decoded,hc⟩
      let d : ↥old := ⟨w,hw⟩
      have equal : get d = c := Option.some.inj ((getSpec d).1.symm.trans decoded)
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,by simpa only [equal] using hc⟩,rfl⟩
  have sum : (hits x).card+(misses x).card = old.card := by
    simpa only [hits,misses,Fintype.card_coe,card_univ] using
      card_filter_add_card_filter_not (s := (univ : Finset ↥old))
        (fun d => eval (get d) x = target x)
  have sumQ : ((hits x).card : ℚ)+((misses x).card : ℚ) = (old.card : ℚ) := by
    exact_mod_cast sum
  have hxQ : (old.card : ℚ) ≤ (2*(n : ℚ))*((misses x).card : ℚ) := by exact_mod_cast hx
  have npos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have deficit : (old.card : ℚ)/(2*(n : ℚ)) ≤ (misses x).card := by
    apply (div_le_iff₀ (by positivity)).mpr
    rwa [mul_comm]
  refine ⟨x,?_⟩
  rw [← map,card_map]
  rw [show (1-(1 : ℚ)/(2*(n : ℚ)))*(old.card : ℚ) =
      (old.card : ℚ)-(old.card : ℚ)/(2*(n : ℚ)) by ring]
  linarith

theorem address_mem (n : ℕ) (rows : List (List Bool))
    (width : ∀ row ∈ rows, row.length = n) (row : List Bool) (member : row ∈ rows) :
    row ∈ (List.range rows.length).map
      (fun i => List.ofFn fun j : Fin n => rows.flatten[i*n+j.val]?.getD false) := by
  have slot (r : List (List Bool)) (h : ∀ z ∈ r, z.length = n)
      (i j : ℕ) (hi : i < r.length) (hj : j < n) :
      r.flatten[i*n+j]? = r[i][j]? := by
    induction r generalizing i with
    | nil => simp at hi
    | cons a as ih =>
      have len := h a (by simp)
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.zero_add,List.flatten_cons]
        exact List.getElem?_append_left (len ▸ hj)
      | succ i =>
        rw [List.flatten_cons,show (i+1)*n+j = a.length+(i*n+j) by rw [len,Nat.add_mul]; omega]
        rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) i (by simpa using hi)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr hi,?_⟩
  have len := width rows[i] (List.getElem_mem hi)
  apply List.ext_getElem
  · simp [len]
  · intro j hj hrow
    rw [List.getElem_ofFn,slot rows width i j hi (by simpa using hj)]
    simp [List.getElem?_eq_getElem hrow]

end OMA.GapAntiPureSampling

/- Pure arithmetic for selecting a score without evaluating any circuit code. -/

namespace OMA.GapAntiPureScore

theorem comparator (pairs : List (Bool × Bool)) :
    let next := fun (p : Bool × Bool × Bool) b =>
      if p.1 then (false,false,if b then true else if p.2.1 then false else p.2.2)
      else (true,b,p.2.2)
    let index := fun (xs : List Bool) =>
      (xs.foldl (fun (p : ℕ × ℕ) b => (p.1+1,if b then p.1+1 else p.2)) (0,0)).2
    (((pairs.flatMap (fun p => [p.1,p.2])).foldl next (false,false,true)).2.2) =
      decide (index (pairs.map Prod.fst) ≤ index (pairs.map Prod.snd)) := by
  let next := fun (p : Bool × Bool × Bool) b =>
    if p.1 then (false,false,if b then true else if p.2.1 then false else p.2.2)
    else (true,b,p.2.2)
  let update := fun (p : ℕ × ℕ) (b : Bool) => (p.1+1,if b then p.1+1 else p.2)
  let index := fun (xs : List Bool) => (xs.foldl update (0,0)).2
  have count (xs : List Bool) (p : ℕ × ℕ) : (xs.foldl update p).1 = p.1+xs.length := by
    induction xs generalizing p with
    | nil => simp
    | cons b bs ih => simp [List.foldl_cons,ih,update,Nat.add_comm,Nat.add_left_comm]
  have endBit (xs : List Bool) (b : Bool) :
      index (xs++[b]) = if b then xs.length+1 else index xs := by
    simp [index,List.foldl_append,update,count]
  have bounded (xs : List Bool) : index xs ≤ xs.length := by
    induction xs using List.reverseRecOn with
    | nil => decide
    | append_singleton xs b ih => cases b <;> simp [endBit] <;> omega
  change ((pairs.flatMap (fun p => [p.1,p.2])).foldl next (false,false,true)).2.2 = _
  have equality : (pairs.flatMap (fun p => [p.1,p.2])).foldl next (false,false,true) =
      (false,false,decide (index (pairs.map Prod.fst) ≤ index (pairs.map Prod.snd))) := by
    induction pairs using List.reverseRecOn with
    | nil => rfl
    | append_singleton ps p ih =>
      rcases p with ⟨l,r⟩
      rw [List.flatMap_append,List.foldl_append,ih]
      have ll := bounded (ps.map Prod.fst)
      have lr := bounded (ps.map Prod.snd)
      cases l <;> cases r <;> simp [next,endBit] at * <;> omega
  rw [equality]

theorem choice (n before best pick rankBest rankPick : ℕ) (hn : 0 < n)
    (order : rankPick ≤ rankBest)
    (bestFits : let a : ℕ := if rankBest = 0 then 0 else 2^(rankBest-1)
      if best = 0 then a = 0 else best^(40*n) < 4*a ∧ a < 4*best^(40*n))
    (pickFits : let a : ℕ := if rankPick = 0 then 0 else 2^(rankPick-1)
      if pick = 0 then a = 0 else pick^(40*n) < 4*a ∧ a < 4*pick^(40*n))
    (moves : (best : ℚ) ≤ (1-1/(2*(n : ℚ)))*(before : ℚ)) :
    (pick : ℚ) ≤ (1-1/(4*(n : ℚ)))*(before : ℚ) := by
  let weight (r : ℕ) : ℕ := if r = 0 then 0 else 2^(r-1)
  have mono : weight rankPick ≤ weight rankBest := by
    by_cases h : rankPick = 0
    · simp [weight,h]
    have hb : rankBest ≠ 0 := by omega
    simp only [weight,h,hb,if_false]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hClose : (pick : ℚ) ≤ (1+1/(8*(n : ℚ)))*(best : ℚ) := by
    by_cases zero : pick = 0
    · subst pick
      positivity
    change (if pick = 0 then weight rankPick = 0 else
      pick^(40*n) < 4*weight rankPick ∧ weight rankPick < 4*pick^(40*n)) at pickFits
    simp only [zero,if_false] at pickFits
    have goodNonzero : best ≠ 0 := by
      intro gone
      have eq : weight rankBest = 0 := by simpa [weight,gone] using bestFits
      omega
    change (if best = 0 then weight rankBest = 0 else
      best^(40*n) < 4*weight rankBest ∧ weight rankBest < 4*best^(40*n)) at bestFits
    simp only [goodNonzero,if_false] at bestFits
    by_contra! broken
    have sep := GapCountingAmplification.power_separation (8*n) 5 (by omega)
      (best : ℚ) (pick : ℚ) (by positivity) (by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using broken.le)
    have sep' : 32*best^(40*n) ≤ pick^(40*n) := by
      norm_num [← Nat.mul_assoc] at sep
      exact_mod_cast sep
    omega
  let r : ℚ := 1/(8*(n : ℚ))
  have rn : 0 ≤ r := by positivity
  have e1 : 1/(4*(n : ℚ)) = 2*r := by dsimp [r]; field_simp; ring
  have e2 : 1/(2*(n : ℚ)) = 4*r := by dsimp [r]; field_simp; ring
  have slack : (1+r)*(1-4*r) ≤ 1-2*r := by nlinarith [sq_nonneg r]
  rw [e1]
  rw [e2] at moves
  calc
    _ ≤ (1+r)*(best : ℚ) := hClose
    _ ≤ (1+r)*((1-4*r)*(before : ℚ)) := mul_le_mul_of_nonneg_left moves (by linarith)
    _ = (1+r)*(1-4*r)*(before : ℚ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slack (by positivity)

end OMA.GapAntiPureScore

/- A contraction hypothesis is needed only through the last actual sample. -/

namespace OMA.GapAntiPureCutoff

theorem cutoff (count : ℕ → ℕ) (n W rounds : ℕ) (hn : 0 < n)
    (initial : count 0 ≤ 2^W) (decreasing : Antitone count)
    (contract : ∀ i < rounds, 0 < count i →
      (count (i+1) : ℚ) ≤ (1-1/(4*(n : ℚ)))*(count i : ℚ))
    (enough : 4*n*(W+1) ≤ rounds) : count rounds = 0 := by
  let bounded (i : ℕ) := if i ≤ rounds then count i else 0
  have initial' : bounded 0 ≤ 2^W := by simpa [bounded] using initial
  have decreases : Antitone bounded := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases h : i+1 ≤ rounds
    · simpa [bounded,h,show i ≤ rounds by omega] using decreasing (Nat.le_succ i)
    · simp [bounded,h]
  have shrink : ∀ i, 0 < bounded i →
      (bounded (i+1) : ℚ) ≤ (1-1/(4*(n : ℚ)))*(bounded i : ℚ) := by
    intro i live
    by_cases h : i < rounds
    · simpa [bounded,h,show i ≤ rounds by omega,show i+1 ≤ rounds by omega] using
        contract i h (by simpa [bounded,show i ≤ rounds by omega] using live)
    · have hp : (0 : ℚ) < n := by exact_mod_cast hn
      have unit : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have nonneg : 0 ≤ (1 : ℚ)-1/(4*(n : ℚ)) :=
        sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
      simp only [bounded,show ¬ i+1 ≤ rounds by omega,if_false,Nat.cast_zero]
      exact mul_nonneg nonneg (by positivity)
  have h := GapAnticheckerCutoff.antiChecker_cutoff_after bounded n W 0 rounds
    hn initial' decreases shrink enough
  exact Nat.eq_zero_of_le_zero (by simpa [bounded] using h)

end OMA.GapAntiPureCutoff

/- The four independent interfaces for the size-limited anti-checker split. -/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1

open ComplexityTheory

def H1 : Prop := by
  classical
  exact
    let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
    let valid := fun n (c : Circuit) =>
      c.2 < n+c.1.length ∧ ∀ j (h : j<c.1.length),
        c.1[j].2.1 < n+j ∧ c.1[j].2.2 < n+j
    let run := fun (c : Circuit) (x : List Bool) =>
      let wires := c.1.foldl (fun w g =>
        w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
      wires[c.2]?.getD false
    let poly := fun L : DecisionProblem => ∃ A d : ℕ, ∀ n > 0,
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n → run c x = L x
    (∀ L ∈ NP, poly L) →
    ∃ (dec : (W : ℕ) → (Fin W → Bool) → Option Circuit) (k : ℕ),
      ∀ q ≥ 2, ∃ m₀ ≥ 1, ∀ m ≥ m₀,
        let n := q*m
        let s := 2^m/(10*n)
        let W := 2^(3*m)
        (∀ c : Circuit, valid n c → c.1.length ≤ s → ∃ w, dec W w = some c) ∧
        ∀ i < 2^(10*m), ∃ flags : List Circuit,
          flags.length = W*(40*n)+3 ∧
          (∀ c ∈ flags, valid (n+s+(i+1)+3+(i+1)*(n+1)) c ∧ c.1.length ≤ 2^(k*m)) ∧
          ∀ ps : List (List Bool × Bool), ps.length = i+1 →
          (∀ p ∈ ps, p.1.length = n) →
          let count := (@Finset.filter (Fin W → Bool) (fun w =>
            ∃ c : Circuit, dec W w = some c ∧ valid n c ∧ c.1.length ≤ s ∧
              ∀ p ∈ ps, run c p.1 = p.2) (fun _ => Classical.propDecidable _) Finset.univ).card
          let unary := fun j => List.replicate j true ++ [false]
          let frame := (unary n ++ unary s ++ unary (i+1)) ++
            ps.flatMap (fun p => p.1 ++ [p.2])
          let last := ((flags.map (fun c => run c frame)).foldl
            (fun (p : ℕ × ℕ) b => (p.1+1,if b then p.1+1 else p.2)) (0,0)).2
          let score : ℕ := if last = 0 then 0 else 2^(last-1)
          if count = 0 then score = 0
          else count^(40*n) < 4*score ∧ score < 4*count^(40*n)

def H2 : Prop :=
  let Gate := (Bool → Bool → Bool) × ℕ × ℕ
  let C := List Gate × ℕ
  let MC := List Gate × List ℕ
  let valid := fun n (gs : List Gate) =>
    ∀ j (h : j<gs.length), gs[j].2.1 < n+j ∧ gs[j].2.2 < n+j
  let eval := fun (gs : List Gate) (x : List Bool) =>
    gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
  let read := fun (g : MC) (x : List Bool) => g.2.map (fun j => (eval g.1 x)[j]?.getD false)
  let run := fun (c : C) (x : List Bool) => (eval c.1 x)[c.2]?.getD false
  let circuit := fun n (c : C) => c.2 < n+c.1.length ∧ valid n c.1
  let multi := fun n (g : MC) => (∀ j ∈ g.2, j < n+g.1.length) ∧ valid n g.1
  let Sample := List Bool × Bool
  let payload := fun (ps : List Sample) => ps.flatMap (fun p => p.1 ++ [p.2])
  let label := fun (x a : List Bool) => x[a.foldl (fun j b => 2*j+cond b 1 0) 0]?.getD false
  let last := fun (xs : List Bool) =>
    (xs.foldl (fun (p : ℕ × ℕ) b => (p.1+1,if b then p.1+1 else p.2)) (0,0)).2
  ∀ n s i V, ∀ (flags : List C) (cmp : C) (g : MC),
    let B := flags.length
    (∀ c ∈ flags, circuit (n+s+i+4+(i+1)*(n+1)) c ∧ c.1.length ≤ V) →
    circuit (2*B) cmp → (∀ u v, u.length = B → v.length = B →
      run cmp ((u.zip v).flatMap fun p => [p.1,p.2]) = decide (last u ≤ last v)) →
    multi (2^n) g → g.2.length = 2+i*(n+1) →
    ∃ out : MC, multi (2^n) out ∧ out.2.length = 2+(i+1)*(n+1) ∧
      out.1.length ≤ g.1.length+2^n*(B*V+cmp.1.length+3*(B+n+1)) ∧
      ∀ (x : List Bool) (ps : List Sample), x.length = 2^n → ps.length = i →
      (∀ p ∈ ps, p.1.length = n) → read g x = [false,true]++payload ps →
      let unary := fun j => List.replicate j true ++ [false]
      let bits := fun (a : List Bool) => payload (ps++[(a,label x a)])
      let rank := fun a => last (flags.map (fun c => run c ((unary n++unary s++unary (i+1))++bits a)))
      ∃ a : List Bool, a.length = n ∧ read out x = [false,true]++bits a ∧
        ∀ b : List Bool, b.length = n → rank a ≤ rank b

def H3 : Prop :=
  let Gate := (Bool → Bool → Bool) × ℕ × ℕ
  let Multi := List Gate × List ℕ
  let valid := fun n (g : Multi) =>
    (∀ j ∈ g.2, j < n+g.1.length) ∧
      ∀ j (h : j<g.1.length), g.1[j].2.1 < n+j ∧ g.1[j].2.2 < n+j
  let read := fun (g : Multi) (x : List Bool) =>
    let wires := g.1.foldl (fun w a =>
      w ++ [a.1 (w[a.2.1]?.getD false) (w[a.2.2]?.getD false)]) x
    g.2.map fun j => wires[j]?.getD false
  let Sample := List Bool × Bool
  let payload := fun (ps : List Sample) => ps.flatMap (fun p => p.1 ++ [p.2])
  let shape := fun n i (ps : List Sample) => ps.length = i ∧ ∀ p ∈ ps, p.1.length = n
  ∀ n t cost, ∀ step : List Bool → List Sample → Sample → Prop,
    (∀ i < t, ∀ g : Multi, valid (2^n) g → g.2.length = 2+i*(n+1) →
      ∃ out : Multi, valid (2^n) out ∧ out.2.length = 2+(i+1)*(n+1) ∧
        out.1.length ≤ g.1.length+cost ∧
        ∀ x : List Bool, x.length = 2^n → ∀ ps : List Sample, shape n i ps →
        read g x = [false,true]++payload ps →
        ∃ p : Sample, p.1.length = n ∧ step x ps p ∧
          read out x = [false,true]++payload (ps++[p])) →
    ∃ g : Multi, valid (2^n) g ∧ g.2.length = t*n ∧ g.1.length ≤ 2+t*cost ∧
      ∀ x : List Bool, x.length = 2^n →
        ∃ ps : List Sample, shape n t ps ∧ read g x = (ps.map Prod.fst).flatten ∧
          ∀ j (h : j<ps.length), step x (ps.take j) ps[j]

def H4 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun n (c : Circuit) =>
    c.2 < n+c.1.length ∧ ∀ j (h : j<c.1.length),
      c.1[j].2.1 < n+j ∧ c.1[j].2.2 < n+j
  let run := fun (c : Circuit) (x : List Bool) =>
    let w := c.1.foldl (fun w a => w ++ [a.1 (w[a.2.1]?.getD false) (w[a.2.2]?.getD false)]) x
    w[c.2]?.getD false
  let poly := fun L : DecisionProblem => ∃ A d : ℕ, ∀ n > 0,
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
      ∀ x : List Bool, x.length = n → run c x = L x
  let majority := fun xs : List Bool => decide (xs.length/2 < (xs.filter id).length)
  let compare := fun xs : List Bool =>
    (xs.foldl (fun (p : Bool × Bool × Bool) b =>
      if p.1 then (false,false,if b then true else if p.2.1 then false else p.2.2)
      else (true,b,p.2.2)) (false,false,true)).2.2
  (∀ L ∈ NP, poly L) → poly majority ∧ poly compare ∧
    ∃ A d : ℕ, ∀ n s, 0<n → ∀ cs : List Circuit, cs.length = n →
      (∀ c ∈ cs, valid n c ∧ c.1.length ≤ s) →
      ∃ out : Circuit, valid n out ∧ out.1.length ≤ n*s+A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n →
          run out x = majority (cs.map (fun c => run c x))

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1

/- Compose the four independently size-bounded anti-checker proof steps. -/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1

open ComplexityTheory

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H1 := by
  classical
  intro producer stage iterate auxiliary
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H1
  dsimp only
  intro np
  obtain ⟨dec,ks,produce⟩ := producer np
  obtain ⟨_,⟨A,d,compareFamily⟩,C,e,combine⟩ := auxiliary np
  let kc := A+13*d
  let k := ks+kc+18
  refine ⟨k+12,2,le_rfl,?_⟩
  intro q hq
  obtain ⟨start,ready⟩ := Filter.eventually_atTop.mp
    ((GapAnticheckerBudget.eventually_witness_width q).and
      (GapAnticheckerBudget.eventually_majority_budget q C e))
  obtain ⟨start',_,haveFlags⟩ := produce q hq
  refine ⟨max start' (max start (max 16 q)),by omega,?_⟩
  intro m hm
  let n := q*m
  let s := 2^m/(10*n)
  let W := 2^(3*m)
  let t := 2^(10*m)
  let B := W*(40*n)+3
  let cost := 2^n*2^(k*m)
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun j (c : Circuit) => c.2 < j+c.1.length ∧
    ∀ i (hi : i<c.1.length), c.1[i].2.1 < j+i ∧ c.1[i].2.2 < j+i
  let eval := fun (c : Circuit) (x : List Bool) =>
    (c.1.foldl (fun w g => w++[g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  let label := fun (table a : List Bool) => table[a.foldl (fun j b => 2*j+cond b 1 0) 0]?.getD false
  let small := fun U (table : List Bool) => ∃ c : Circuit, valid n c ∧ c.1.length ≤ U ∧
      ∀ a : List Bool, a.length = n → eval c a = label table a
  let live := fun (ps : List (List Bool × Bool)) =>
    @Finset.filter (Fin W → Bool) (fun w => ∃ c : Circuit,
      dec W w = some c ∧ valid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ ps, eval c p.1 = p.2)
      (fun _ => Classical.propDecidable _) Finset.univ
  let step := fun (table : List Bool) (ps : List (List Bool × Bool)) (p : List Bool × Bool) =>
    p.2 = label table p.1 ∧
    (¬small (2^m) table → (live ps).Nonempty →
      ((live (ps++[p])).card : ℚ) ≤ (1-1/(4*(n : ℚ)))*((live ps).card : ℚ))
  have hm0 : 0 < m := by omega
  have large : 16 ≤ n := (show 16 ≤ m by omega).trans (by
    simpa [n] using Nat.mul_le_mul_right m (show 1 ≤ q by omega))
  have hn : 0 < n := by omega
  have nWide : n+3 ≤ 2^(m-1) := (ready m (by omega)).1
  have nBound : n ≤ 2^m :=
    (show n ≤ 2^(m-1) by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have tensorBound := GapHashResourceBounds.tensor_width_bound n W m hm0 nBound le_rfl
  have ⟨Bbound,cmpArity⟩ := GapHashResourceBounds.score_width_bound (W*(40*n)) m hm0 tensorBound
  obtain ⟨cmp,vCmp,cCmp,rCmp⟩ := compareFamily (2*B) (by dsimp [B]; omega)
  have cmpBudget : cmp.1.length ≤ 2^(kc*m) :=
    cCmp.trans (GapHashResourceBounds.absorb_polynomial A d (2*B) 12 m hm0 cmpArity)
  obtain ⟨cover,scoring⟩ := haveFlags m (by omega)
  have ofFn (a : List Bool) (width : a.length = n) :
      ∃ w : Fin n → Bool, List.ofFn w = a := by
    refine ⟨fun i => a[i.val]'(by rw [width]; exact i.isLt),?_⟩
    apply List.ext_getElem
    · simp [width]
    · intro i hi hj
      simp
  have next (ps : List (List Bool × Bool)) (p : List Bool × Bool) (w : Fin W → Bool) :
      w ∈ live (ps++[p]) ↔ w ∈ live ps ∧ ∃ c : Circuit, dec W w = some c ∧ eval c p.1 = p.2 := by
    simp only [live,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨c,codec,cv,sz,labels⟩
      exact ⟨⟨c,codec,cv,sz,fun a ha => labels a (by simp [ha])⟩,c,codec,labels p (by simp)⟩
    · rintro ⟨⟨c,codec,cv,sz,labels⟩,d,codeD,correct⟩
      have same : c = d := Option.some.inj (codec.symm.trans codeD)
      subst d
      refine ⟨c,codec,cv,sz,fun a ha => ?_⟩
      rcases (by simpa using ha : a ∈ ps ∨ a = p) with prior | rfl
      · exact labels _ prior
      · exact correct
  have shrinks (table : List Bool) (ps : List (List Bool × Bool))
      (hard : ¬small (2^m) table) (nonempty : (live ps).Nonempty) :
      ∃ a : Fin n → Bool,
        ((live (ps++[(List.ofFn a,label table (List.ofFn a))])).card : ℚ) ≤
          (1-1/(2*(n : ℚ)))*((live ps).card : ℚ) := by
    apply GapAntiPureSampling.shrink n large (by simp) (live ps) nonempty (dec W)
      (fun c : Circuit => valid n c ∧ c.1.length ≤ s) (fun c a => eval c (List.ofFn a))
      (fun a => label table (List.ofFn a))
    · intro w h
      simp only [live,Finset.mem_filter,Finset.mem_univ,true_and] at h
      obtain ⟨c,codec,vc,sz,_⟩ := h
      exact ⟨c,codec,vc,sz⟩
    · intro a w
      exact next ps (List.ofFn a,label table (List.ofFn a)) w
    · intro vote good
      by_contra! all
      let cs := List.ofFn vote
      have count : cs.length = n := by simp [cs]
      have fits : ∀ c ∈ cs, valid n c ∧ c.1.length ≤ s := by
        intro c h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact good i
      obtain ⟨out,vo,used,evaluate⟩ := combine n s hn cs count fits
      apply hard
      refine ⟨out,vo,used.trans (ready m (by omega)).2,?_⟩
      intro a ha
      obtain ⟨w,rfl⟩ := ofFn a ha
      have evaluated := evaluate (List.ofFn w) (by simp)
      change eval out (List.ofFn w) = _ at evaluated
      rw [evaluated]
      simpa [cs,List.map_ofFn,Function.comp_def] using
        GapAntiPureSampling.majority_value (fun j => eval (vote j) (List.ofFn w))
          (label table (List.ofFn w)) (all w)
  have constructed := iterate n t cost step
  obtain ⟨g,vg,gl,gs,trace⟩ := constructed (by
    intro i hi old vo ol
    obtain ⟨flags,length,good,fit⟩ := scoring i hi
    have blen : flags.length = B := length
    have cmpReady : valid (2*flags.length) cmp := by simpa [blen] using vCmp
    have cmpReads : ∀ u v : List Bool, u.length = flags.length → v.length = flags.length →
        eval cmp ((u.zip v).flatMap fun p => [p.1,p.2]) =
          decide (((u.foldl (fun (p : ℕ × ℕ) b => (p.1+1,if b then p.1+1 else p.2)) (0,0)).2) ≤
            ((v.foldl (fun (p : ℕ × ℕ) b => (p.1+1,if b then p.1+1 else p.2)) (0,0)).2)) := by
      intro u v ul vl
      have hlen : ((u.zip v).flatMap fun p => [p.1,p.2]).length = 2*B := by
        simp [List.length_flatMap,ul,vl,blen,Nat.mul_comm]
      have computed := rCmp _ hlen
      change eval cmp ((u.zip v).flatMap fun p => [p.1,p.2]) = _ at computed
      rw [computed]
      have a : (u.zip v).map Prod.fst = u := List.map_fst_zip (by omega)
      have b : (u.zip v).map Prod.snd = v := List.map_snd_zip (by omega)
      simpa only [a,b] using GapAntiPureScore.comparator (u.zip v)
    obtain ⟨out,outValid,outLen,outCost,outRead⟩ := stage n s i (2^(ks*m)) flags cmp old
      (fun c h => by
        have v := good c h
        rw [show n+s+i+4+(i+1)*(n+1) = n+s+(i+1)+3+(i+1)*(n+1) by omega]
        exact v) cmpReady cmpReads vo ol
    refine ⟨out,outValid,outLen,?_,?_⟩
    · have charge := GapHashResourceBounds.round_gate_bound m n B (2^(ks*m)) cmp.1.length
        ks kc hm0 nBound Bbound le_rfl cmpBudget
      rw [blen] at outCost
      have actual : B*2^(ks*m)+cmp.1.length+3*(B+n+1) =
          B*2^(ks*m)+(cmp.1.length+3*(B+(n+1))) := by omega
      rw [actual] at outCost
      exact outCost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ charge) _)
    · intro table ht ps shapeEq before
      obtain ⟨a,ha,encoded,minimum⟩ := outRead table ps ht shapeEq.1 shapeEq.2 before
      refine ⟨(a,label table a),ha,⟨rfl,?_⟩,encoded⟩
      intro hard liveNow
      obtain ⟨b,best⟩ := shrinks table ps hard liveNow
      let last (x : List Bool) :=
        let unary := fun j => List.replicate j true ++ [false]
        let payload := (ps++[(x,label table x)]).flatMap (fun p => p.1++[p.2])
        ((flags.map (fun c => eval c ((unary n++unary s++unary (i+1))++payload))).foldl
          (fun (p : ℕ × ℕ) b => (p.1+1,if b then p.1+1 else p.2)) (0,0)).2
      have shape' (x : List Bool) (width : x.length = n) :
          ∀ p ∈ ps++[(x,label table x)], p.1.length = n := by
        intro p h
        rcases (by simpa using h : p ∈ ps ∨ p = (x,label table x)) with before | rfl
        · exact shapeEq.2 p before
        · exact width
      have goodScore := fit (ps++[(List.ofFn b,label table (List.ofFn b))])
        (by simp [shapeEq.1]) (shape' _ (by simp))
      have pickedScore := fit (ps++[(a,label table a)]) (by simp [shapeEq.1]) (shape' _ ha)
      exact GapAntiPureScore.choice n _ _ _ (last (List.ofFn b)) (last a) hn
        (minimum _ (by simp)) goodScore pickedScore best)
  refine ⟨g,vg,gl,gs.trans (GapHashResourceBounds.total_gate_bound m n k hm0),?_⟩
  intro table ht hard c vc sc
  obtain ⟨ps,shapeEq,readG,steps⟩ := trace table ht
  let count (i : ℕ) := (live (ps.take i)).card
  have init : count 0 ≤ 2^W := by
    have bound := Finset.card_le_univ (live (ps.take 0))
    simpa [count] using bound
  have decreasing : Antitone count := by
    intro i j ij
    apply Finset.card_le_card
    intro w h
    simp only [live,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    obtain ⟨z,codec,vz,sz,labels⟩ := h
    refine ⟨z,codec,vz,sz,fun p hp => labels p ?_⟩
    have prefixEq : (ps.take j).take i = ps.take i := by
      simp [List.take_take,Nat.min_eq_left ij,Nat.min_eq_right ij]
    rw [← prefixEq] at hp
    exact List.mem_of_mem_take hp
  have contract : ∀ i < t, 0 < count i → (count (i+1) : ℚ) ≤
      (1-1/(4*(n : ℚ)))*(count i : ℚ) := by
    intro i hi positive
    have ix : i < ps.length := by rwa [shapeEq.1]
    have sz := (steps i ix).2 hard (Finset.card_pos.mp positive)
    simpa only [count,List.take_succ_eq_append_getElem ix] using sz
  have enough : 4*n*(W+1) ≤ t := by
    have b := GapAnticheckerCutoff.scaled_round_budget q m W hm0 (by omega) le_rfl
    change 4*n*(W+1)+n^3 ≤ t at b
    omega
  have zero := GapAntiPureCutoff.cutoff count n W t hn init decreasing contract enough
  have none : (live ps).card = 0 := by simpa [count,←shapeEq.1] using zero
  have someMismatch : ∃ p ∈ ps, eval c p.1 ≠ p.2 := by
    by_contra! all
    obtain ⟨w,hw⟩ := cover c vc sc
    have inLive : w ∈ live ps := by
      simp only [live,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨c,hw,vc,sc,all⟩
    have pos := (show (live ps).Nonempty from ⟨w,inLive⟩).card_pos
    omega
  obtain ⟨p,member,disagree⟩ := someMismatch
  refine ⟨p.1,?_,?_⟩
  · let wires := g.1.foldl (fun w gate =>
      w++[gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    let out := g.2.map (fun j => wires[j]?.getD false)
    change out = (ps.map Prod.fst).flatten at readG
    change p.1 ∈ (List.range t).map (fun i => List.ofFn fun j : Fin n =>
      out[i*n+j.val]?.getD false)
    rw [readG]
    have width : ∀ a ∈ ps.map Prod.fst, a.length = n := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact shapeEq.2 _ hp
    simpa only [List.length_map,shapeEq.1] using
      GapAntiPureSampling.address_mem n (ps.map Prod.fst) width p.1 (List.mem_map_of_mem member)
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp member
    have correct := (steps j hj).1
    change eval c ps[j].1 ≠ label table ps[j].1
    rwa [← correct]

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1
