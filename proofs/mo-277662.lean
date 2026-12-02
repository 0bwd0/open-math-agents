import OMAStatements.S_mo_277662
import Mathlib

open OMA.S_mo_277662

theorem OMA.s1277662 (p q lp lq : ℝ) (hp0 : 0 < p) (hq : q = 1 - p) (hq0 : 0 < q) (hq1 : q < 1)
    (hlp : lp = Real.log p) (hlq : lq = Real.log q) :
    HasSum (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i))
      ((2 * lp * p ^ 2) * (1 - q ^ 2)⁻¹ + (2 * lq * p ^ 2) * (q ^ 2 / (1 - q ^ 2) ^ 2)) := by
  have hr0 : 0 ≤ q ^ 2 := by positivity
  have hr1 : q ^ 2 < 1 := by nlinarith
  have g1 : HasSum (fun i : ℕ => (q ^ 2) ^ i) (1 - q ^ 2)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have g2 : HasSum (fun i : ℕ => (i : ℝ) * (q ^ 2) ^ i) (q ^ 2 / (1 - q ^ 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by
      rw [Real.norm_of_nonneg hr0]
      exact hr1)
  have hterm1 : ∀ i : ℕ, Pdiag p i * Real.log (Pdiag p i)
      = (2 * lp * p ^ 2) * (q ^ 2) ^ i + (2 * lq * p ^ 2) * ((i : ℝ) * (q ^ 2) ^ i) := by
    intro i
    unfold Pdiag
    rw [← hq]
    have h1 : Real.log ((q ^ i * p) ^ 2) = 2 * ((i : ℝ) * lq + lp) := by
      rw [Real.log_pow, Real.log_mul (pow_ne_zero i hq0.ne') hp0.ne', Real.log_pow, ← hlq, ← hlp]
      norm_num
    rw [h1, ← pow_mul, mul_comm 2 i, pow_mul]
    ring
  rw [funext hterm1]
  exact (g1.mul_left _).add (g2.mul_left _)

theorem OMA.term277662 (p q lp lq : ℝ) (hp0 : 0 < p) (hq : q = 1 - p) (hq0 : 0 < q)
    (hlp : lp = Real.log p) (hlq : lq = Real.log q) (i d : ℕ) :
    Poff p (i, d) * Real.log (Poff p (i, d))
      = (2 * p ^ 2 * q * (Real.log 2 + 2 * lp + lq)) * ((q ^ 2) ^ i * q ^ d)
        + (4 * p ^ 2 * lq * q) * (((i : ℝ) * (q ^ 2) ^ i) * q ^ d)
        + (2 * p ^ 2 * lq * q) * ((q ^ 2) ^ i * ((d : ℝ) * q ^ d)) := by
  unfold Poff
  rw [← hq]
  simp only
  have hA : (0 : ℝ) < q ^ i * p := by positivity
  have hB : (0 : ℝ) < q ^ (i + d + 1) * p := by positivity
  have h1 : Real.log (2 * (q ^ i * p) * (q ^ (i + d + 1) * p))
      = Real.log 2 + ((i : ℝ) * lq + lp) + (((i : ℝ) + d + 1) * lq + lp) := by
    rw [Real.log_mul (by positivity) hB.ne', Real.log_mul two_ne_zero hA.ne',
      Real.log_mul (pow_ne_zero _ hq0.ne') hp0.ne', Real.log_mul (pow_ne_zero _ hq0.ne') hp0.ne',
      Real.log_pow, Real.log_pow, ← hlq, ← hlp]
    push_cast
    ring
  have h2 : q ^ (i + d + 1) = q ^ i * q ^ d * q := by
    rw [pow_succ, pow_add]
  have h3 : (q ^ 2) ^ i = q ^ i * q ^ i := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
  rw [h1, h2, h3]
  generalize q ^ i = u
  generalize q ^ d = v
  ring

theorem OMA.prodA277662 (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun x : ℕ × ℕ => a ^ x.1 * b ^ x.2) ((1 - a)⁻¹ * (1 - b)⁻¹) := by
  have g1 : HasSum (fun i : ℕ => a ^ i) (1 - a)⁻¹ := hasSum_geometric_of_lt_one ha0 ha1
  have g3 : HasSum (fun d : ℕ => b ^ d) (1 - b)⁻¹ := hasSum_geometric_of_lt_one hb0 hb1
  have hsm : Summable (fun x : ℕ × ℕ => (fun i : ℕ => a ^ i) x.1 * (fun d : ℕ => b ^ d) x.2) :=
    Summable.mul_of_nonneg g1.summable g3.summable (fun i => pow_nonneg ha0 i)
      (fun d => pow_nonneg hb0 d)
  exact g1.mul g3 hsm

theorem OMA.prodB277662 (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun x : ℕ × ℕ => ((x.1 : ℝ) * a ^ x.1) * b ^ x.2) ((a / (1 - a) ^ 2) * (1 - b)⁻¹) := by
  have g2 : HasSum (fun i : ℕ => (i : ℝ) * a ^ i) (a / (1 - a) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by
      rw [Real.norm_of_nonneg ha0]
      exact ha1)
  have g3 : HasSum (fun d : ℕ => b ^ d) (1 - b)⁻¹ := hasSum_geometric_of_lt_one hb0 hb1
  have hsm : Summable (fun x : ℕ × ℕ => (fun i : ℕ => (i : ℝ) * a ^ i) x.1
      * (fun d : ℕ => b ^ d) x.2) :=
    Summable.mul_of_nonneg g2.summable g3.summable
      (fun i => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg ha0 i)) (fun d => pow_nonneg hb0 d)
  exact g2.mul g3 hsm

theorem OMA.prodC277662 (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun x : ℕ × ℕ => a ^ x.1 * ((x.2 : ℝ) * b ^ x.2)) ((1 - a)⁻¹ * (b / (1 - b) ^ 2)) := by
  have h := OMA.prodB277662 b a hb0 hb1 ha0 ha1
  have h2 := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h
  have e : (fun x : ℕ × ℕ => a ^ x.1 * ((x.2 : ℝ) * b ^ x.2))
      = (fun x : ℕ × ℕ => ((x.1 : ℝ) * b ^ x.1) * a ^ x.2) ∘ (Equiv.prodComm ℕ ℕ) := by
    funext x
    show a ^ x.1 * ((x.2 : ℝ) * b ^ x.2) = ((x.2 : ℝ) * b ^ x.2) * a ^ x.1
    rw [mul_comm]
  rw [e, mul_comm ((1 - a)⁻¹)]
  exact h2

theorem OMA.s2277662 (p q lp lq : ℝ) (hp0 : 0 < p) (hq : q = 1 - p) (hq0 : 0 < q) (hq1 : q < 1)
    (hlp : lp = Real.log p) (hlq : lq = Real.log q) :
    HasSum (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
      ((2 * p ^ 2 * q * (Real.log 2 + 2 * lp + lq)) * ((1 - q ^ 2)⁻¹ * (1 - q)⁻¹)
        + (4 * p ^ 2 * lq * q) * ((q ^ 2 / (1 - q ^ 2) ^ 2) * (1 - q)⁻¹)
        + (2 * p ^ 2 * lq * q) * ((1 - q ^ 2)⁻¹ * (q / (1 - q) ^ 2))) := by
  have hr0 : 0 ≤ q ^ 2 := by positivity
  have hr1 : q ^ 2 < 1 := by nlinarith
  have t1 := OMA.prodA277662 (q ^ 2) q hr0 hr1 hq0.le hq1
  have t2 := OMA.prodB277662 (q ^ 2) q hr0 hr1 hq0.le hq1
  have t3 := OMA.prodC277662 (q ^ 2) q hr0 hr1 hq0.le hq1
  have h := ((t1.mul_left (2 * p ^ 2 * q * (Real.log 2 + 2 * lp + lq))).add
    (t2.mul_left (4 * p ^ 2 * lq * q))).add (t3.mul_left (2 * p ^ 2 * lq * q))
  have e : (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
      = fun x : ℕ × ℕ => (2 * p ^ 2 * q * (Real.log 2 + 2 * lp + lq)) * ((q ^ 2) ^ x.1 * q ^ x.2)
        + (4 * p ^ 2 * lq * q) * (((x.1 : ℝ) * (q ^ 2) ^ x.1) * q ^ x.2)
        + (2 * p ^ 2 * lq * q) * ((q ^ 2) ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
    funext x
    exact OMA.term277662 p q lp lq hp0 hq hq0 hlp hlq x.1 x.2
  rw [e]
  exact h

theorem OMA.alg277662 (p lp lq l2 : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((2 * lp * p ^ 2) * (1 - (1 - p) ^ 2)⁻¹
        + (2 * lq * p ^ 2) * ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2))
      + ((2 * p ^ 2 * (1 - p) * (l2 + 2 * lp + lq)) * ((1 - (1 - p) ^ 2)⁻¹ * (1 - (1 - p))⁻¹)
        + (4 * p ^ 2 * lq * (1 - p)) * (((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2) * (1 - (1 - p))⁻¹)
        + (2 * p ^ 2 * lq * (1 - p)) * ((1 - (1 - p) ^ 2)⁻¹ * ((1 - p) / (1 - (1 - p)) ^ 2)))
      = (2 - 2 * p) / (2 - p) * l2 + 2 * lp + (2 - 2 * p) / p * lq := by
  have e1 : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have e2 : 1 - (1 - p) = p := by ring
  rw [e1, e2]
  have hp' : p ≠ 0 := hp0.ne'
  have h2p : 2 - p ≠ 0 := by linarith
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have s1 := OMA.s1277662 p (1 - p) (Real.log p) (Real.log (1 - p)) hp0 rfl hq0 hq1 rfl rfl
  have s2 := OMA.s2277662 p (1 - p) (Real.log p) (Real.log (1 - p)) hp0 rfl hq0 hq1 rfl rfl
  unfold entropy2
  rw [s1.tsum_eq, s2.tsum_eq]
  exact OMA.alg277662 p (Real.log p) (Real.log (1 - p)) (Real.log 2) hp0 hp1
