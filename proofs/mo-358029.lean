import OMAStatements.S_mo_358029
import Mathlib
open OMA.S_mo_358029 MeasureTheory
private lemma modeadd (m : ℤ) (x y : ℝ) : mode m (x+y) = mode m x * mode m y := by
  unfold mode
  rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma modeper (m : ℤ) : Function.Periodic (mode m) (2 * Real.pi) := by
  intro x; rw [modeadd]; unfold mode; push_cast
  rw [mul_assoc (m : ℂ) (2 * ↑Real.pi), Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma kerper : Function.Periodic kernel (2 * Real.pi) := by
  intro x; unfold kernel arg
  rw [show (x + 2 * Real.pi) / 2 = x/2 + Real.pi by ring, Real.sin_add_pi, neg_sq]
private lemma combine (n : ℤ) (t x : ℝ) : integrand n t (t-x) = mode (n+1) t * ((kernel x : ℂ) * mode (-n) x) := by
  unfold integrand; rw [sub_sub_cancel]; unfold mode
  push_cast; rw [show (n : ℂ) * (↑t - ↑x) * Complex.I = n*t*Complex.I + (-n)*x*Complex.I by ring, Complex.exp_add,
    show ((n : ℂ)+1)*t*Complex.I = n*t*Complex.I + (1:ℂ)*t*Complex.I by ring, Complex.exp_add]; ring
private lemma innerValue (n : ℤ) (t : ℝ) : (∫ s in 0..2*Real.pi, integrand n t s) = mode (n+1) t * ∫ x in 0..2*Real.pi, (kernel x : ℂ) * mode (-n) x := by
  let f := fun x => (kernel x : ℂ) * mode (-n) x
  have hp : Function.Periodic f (2*Real.pi) := fun x => by dsimp [f]; rw [kerper x, modeper _ x]
  have h := intervalIntegral.integral_comp_sub_left (a := t-2*Real.pi) (b := t) (integrand n t) t
  rw [sub_self, sub_sub_cancel] at h
  rw [← h]; simp_rw [combine]; rw [intervalIntegral.integral_const_mul]
  have e := hp.intervalIntegral_add_eq (t-2*Real.pi) 0
  simpa [f] using congrArg (mode (n+1) t * ·) e
private lemma modeint (m : ℤ) (hm : m ≠ 0) : (∫ t in 0..2*Real.pi, mode m t) = 0 := by
  let c : ℂ := m * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (mode m x) x := by
    have d : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by simpa using ((hasDerivAt_id x).ofReal_comp.const_mul c)
    have e := d.cexp.div_const c
    rw [show mode m x = Complex.exp (c * ↑x) by unfold mode c; congr 1; ring]
    simpa [hc] using e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (by apply Continuous.intervalIntegrable; unfold mode; fun_prop)]
  dsimp [c]; push_cast
  rw [show (m:ℂ)*Complex.I*(2*↑Real.pi) = m * (2*↑Real.pi*Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]; simp
theorem OMA.solution : type_of% @OMA.S_mo_358029.main := by
  refine ⟨by simp [arg], ?_⟩
  intro n hn; constructor
  · intro t
    have ha : AnalyticOnNhd ℝ (fun x => arg (t-x)) (Set.uIcc 0 (2*Real.pi)) := by
      intro x _; exact analyticAt_const.mul ((Real.analyticAt_sin.comp ((analyticAt_const.sub analyticAt_id).div_const)).pow 2)
    have hl := ha.meromorphicOn.intervalIntegrable_log_norm
    simp only [Real.norm_eq_abs, Real.log_abs] at hl
    have hk : IntervalIntegrable (fun x => kernel (t-x)) volume 0 (2*Real.pi) := ((hl.sub (intervalIntegrable_const (c := 1))).neg).div_const _
    have hc : IntervalIntegrable (fun x => (kernel (t-x) : ℂ)) volume 0 (2*Real.pi) := ⟨hk.1.ofReal, hk.2.ofReal⟩
    exact (hc.mul_continuousOn (g := mode n) (by unfold mode; fun_prop)).mul_continuousOn (g := fun _ => mode 1 t) continuousOn_const
  · simp_rw [innerValue]; rw [intervalIntegral.integral_mul_const, modeint _ (by omega), zero_mul]
