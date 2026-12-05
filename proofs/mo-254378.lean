import OMAStatements.S_mo_254378
import Mathlib

namespace OMA.Aux254378

open OMA.S_mo_254378

noncomputable section

lemma flow_cont (a p : ℝ) (i : I) : Continuous (fun z : ℝ × ℝ => flow a p i z.1 z.2) := by
  unfold flow
  split_ifs <;> fun_prop

lemma row_cont (A : Coeff) (U : Field) (i : I) (hA : ∀ i j, Continuous (A i j))
    (hU : ∀ j, Continuous (U j)) : Continuous (row A U i) := by
  unfold row
  have h1 := hA i 0
  have h2 := hA i 1
  have h3 := hU 0
  have h4 := hU 1
  fun_prop

lemma term_cont (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C) :
    ∀ n i, Continuous (term a p A G n i) := by
  intro n
  induction n with
  | zero =>
    intro i
    have : Continuous (fun z : ℝ × ℝ => G i (flow a p i (-z.1) z.2)) := by
      have h := flow_cont a p i
      have h2 : Continuous (fun z : ℝ × ℝ => flow a p i (-z.1) z.2) := by
        unfold flow
        split_ifs <;> fun_prop
      exact (hG i).comp h2
    simpa [term] using this
  | succ n ih =>
    intro i
    have hF : Continuous (Function.uncurry
        (fun (z : ℝ × ℝ) (s : ℝ) => row A (term a p A G n) i (s, flow a p i (s - z.1) z.2))) := by
      have h2 : Continuous (fun w : (ℝ × ℝ) × ℝ => flow a p i (w.2 - w.1.1) w.1.2) := by
        unfold flow
        split_ifs <;> fun_prop
      have h3 : Continuous (fun w : (ℝ × ℝ) × ℝ => ((w.2, flow a p i (w.2 - w.1.1) w.1.2) : ℝ × ℝ)) :=
        Continuous.prodMk continuous_snd h2
      exact (row_cont A _ i hA ih).comp h3
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
      (μ := MeasureTheory.volume) hF (continuous_fst : Continuous (fun z : ℝ × ℝ => z.1))
    simpa [term] using this

lemma int_bound_aux (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ s, ‖f s‖ ≤ K * |s| ^ n) :
    ‖∫ s in (0:ℝ)..t, f s‖ ≤ K * |t| ^ (n + 1) / ((n : ℝ) + 1) := by
  rcases le_total 0 t with ht | ht
  · have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := 0) (b := t)
      (f := f) (g := fun s => K * s ^ n) ht
      (Filter.Eventually.of_forall (fun s hs => by
        have := hb s
        rwa [abs_of_nonneg hs.1.le] at this))
      (by apply Continuous.intervalIntegrable; fun_prop)
    have e : ∫ s in (0:ℝ)..t, K * s ^ n = K * t ^ (n + 1) / ((n : ℝ) + 1) := by
      simp [integral_pow, mul_div_assoc]
    rw [e] at h
    rwa [abs_of_nonneg ht]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := t) (b := 0)
      (f := f) (g := fun s => K * (-s) ^ n) ht
      (Filter.Eventually.of_forall (fun s hs => by
        have := hb s
        rwa [abs_of_nonpos hs.2] at this))
      (by apply Continuous.intervalIntegrable; fun_prop)
    have e : ∫ s in t..(0:ℝ), K * (-s) ^ n = K * (-t) ^ (n + 1) / ((n : ℝ) + 1) := by
      rw [intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_neg (a := t) (b := 0) (fun x : ℝ => x ^ n)
      simp only [neg_zero] at this
      rw [this]
      simp [integral_pow, mul_div_assoc]
    rw [e] at h
    rwa [abs_of_nonpos ht]

lemma row_bound (A : Coeff) (U : Field) (i : I) (M : ℝ) (hAM : ∀ i j x, |A i j x| ≤ M) (z : ℝ × ℝ) :
    |row A U i z| ≤ M * (|U 0 z| + |U 1 z|) := by
  unfold row
  calc |A i 0 z.2 * U 0 z + A i 1 z.2 * U 1 z|
      ≤ |A i 0 z.2 * U 0 z| + |A i 1 z.2 * U 1 z| := abs_add_le _ _
    _ = |A i 0 z.2| * |U 0 z| + |A i 1 z.2| * |U 1 z| := by rw [abs_mul, abs_mul]
    _ ≤ M * |U 0 z| + M * |U 1 z| := by
        gcongr <;> apply hAM
    _ = _ := by ring

lemma term_bound (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C) :
    ∀ n i t x, ‖term a p A G n i (t, x)‖ ≤ (2 * M * |t|) ^ n / (n.factorial : ℝ) * C := by
  intro n
  induction n with
  | zero =>
    intro i t x
    simpa [term] using hGC i _
  | succ n ih =>
    intro i t x
    have hc := term_cont a p A G M C hM0 hC0 hA hAM hG hGC
    have key := int_bound_aux ((2 * M) ^ (n + 1) / (n.factorial : ℝ) * C)
      (by positivity) n t
      (fun s => row A (term a p A G n) i (s, flow a p i (s - t) x))
      (by
        have h2 : Continuous (fun s : ℝ => flow a p i (s - t) x) := by
          unfold flow
          split_ifs <;> fun_prop
        exact (row_cont A _ i hA (hc n)).comp (Continuous.prodMk continuous_id h2))
      (by
        intro s
        have h1 := row_bound A (term a p A G n) i M hAM (s, flow a p i (s - t) x)
        have h2 := ih 0 s (flow a p i (s - t) x)
        have h3 := ih 1 s (flow a p i (s - t) x)
        rw [Real.norm_eq_abs] at h2 h3 ⊢
        have h5 : M * (|term a p A G n 0 (s, flow a p i (s - t) x)| + |term a p A G n 1 (s, flow a p i (s - t) x)|)
            ≤ M * (2 * ((2 * M * |s|) ^ n / (n.factorial : ℝ) * C)) := by
          gcongr; linarith
        refine h1.trans (h5.trans (le_of_eq ?_))
        rw [mul_pow, mul_pow, pow_succ]
        field_simp
        ring)
    have e : (2 * M) ^ (n + 1) / (n.factorial : ℝ) * C * |t| ^ (n + 1) / ((n : ℝ) + 1)
        = (2 * M * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) * C := by
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_pow]
      field_simp
      ring
    rw [e] at key
    simpa [term] using key

lemma flow_zero (a p : ℝ) (i : I) (x : ℝ) : flow a p i 0 x = x := by
  unfold flow
  split_ifs <;> simp

lemma term_summable (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C) :
    ∀ i z, Summable (fun n => term a p A G n i z) := by
  intro i z
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (2 * M * |z.1|)).mul_right C) ?_
  intro n
  exact term_bound a p A G M C hM0 hC0 hA hAM hG hGC n i z.1 z.2

lemma series_cont (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C) :
    ∀ i, Continuous (series a p A G i) := by
  intro i
  rw [continuous_iff_continuousAt]
  intro z0
  set T : ℝ := |z0.1| + 1 with hT
  have hU : IsOpen {z : ℝ × ℝ | |z.1| < T} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem : z0 ∈ {z : ℝ × ℝ | |z.1| < T} := by
    show |z0.1| < T
    rw [hT]; linarith
  have hco : ContinuousOn (fun z => ∑' n, term a p A G n i z) {z : ℝ × ℝ | |z.1| < T} := by
    refine continuousOn_tsum (u := fun n => (2 * M * T) ^ n / (n.factorial : ℝ) * C)
      (fun n => (term_cont a p A G M C hM0 hC0 hA hAM hG hGC n i).continuousOn)
      ((Real.summable_pow_div_factorial (2 * M * T)).mul_right C) ?_
    intro n z hz
    refine (term_bound a p A G M C hM0 hC0 hA hAM hG hGC n i z.1 z.2).trans ?_
    have hz' : |z.1| ≤ T := le_of_lt hz
    gcongr
  exact (hco.continuousAt (hU.mem_nhds hmem))

lemma series_zero (a p : ℝ) (A : Coeff) (G : Trace) :
    ∀ i x, series a p A G i (0, x) = G i x := by
  intro i x
  unfold series
  rw [tsum_eq_single 0]
  · simp [term, flow_zero]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [term]

theorem flow_add (a p : ℝ) (i : I) (s u x : ℝ) :
    flow a p i s (flow a p i u x) = flow a p i (s+u) x := by
  unfold flow
  split_ifs
  · rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · have : Real.exp (-(s+u)) = Real.exp (-s) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring


theorem flow_hasDeriv (a p : ℝ) (i : I) (ξ t : ℝ) :
    HasDerivAt (fun s => flow a p i s ξ) (velo a p i (flow a p i t ξ)) t := by
  unfold flow velo
  split_ifs
  · have h := (((hasDerivAt_id t).const_mul (-(1+a))).exp).mul_const ξ
    refine h.congr_deriv ?_
    try simp only [id]
    ring
  · have h := ((((hasDerivAt_id t).neg).exp).mul_const (ξ - p)).const_add p
    refine h.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring

theorem term_summable_aux (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ)
    (term_bound : ∀ n i t x, ‖term a p A G n i (t,x)‖ ≤ (2*M * |t|)^n / (n.factorial : ℝ) * C)
    (i : I) (z : ℝ × ℝ) : Summable (fun n => term a p A G n i z) := by
  obtain ⟨t, x⟩ := z
  exact Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (2*M*|t|)).mul_right C) (fun n => term_bound n i t x)

theorem row_hasSum (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ)
    (term_bound : ∀ n i t x, ‖term a p A G n i (t,x)‖ ≤ (2*M * |t|)^n / (n.factorial : ℝ) * C)
    (i : I) (z : ℝ × ℝ) :
    HasSum (fun n => row A (term a p A G n) i z) (row A (series a p A G) i z) := by
  have h0 := (term_summable_aux a p A G M C term_bound 0 z).hasSum
  have h1 := (term_summable_aux a p A G M C term_bound 1 z).hasSum
  exact (h0.mul_left (A i 0 z.2)).add (h1.mul_left (A i 1 z.2))

theorem series_char (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C)
    (term_cont : ∀ n i, Continuous (term a p A G n i))
    (term_bound : ∀ n i t x, ‖term a p A G n i (t,x)‖ ≤ (2*M * |t|)^n / (n.factorial : ℝ) * C)
    (series_cont : ∀ i, Continuous (series a p A G i)) :
    ∀ i ξ t, series a p A G i (t, flow a p i t ξ) =
      G i ξ + ∫ s in 0..t, row A (series a p A G) i (s, flow a p i s ξ) := by
  intro i ξ t
  have h0 : term a p A G 0 i (t, flow a p i t ξ) = G i ξ := by
    show G i (flow a p i (-t) (flow a p i t ξ)) = G i ξ
    rw [flow_add]; simp [flow_zero]
  have hsucc : ∀ n, term a p A G (n+1) i (t, flow a p i t ξ) =
      ∫ s in 0..t, row A (term a p A G n) i (s, flow a p i s ξ) := by
    intro n
    show (∫ s in 0..t, row A (term a p A G n) i (s, flow a p i (s-t) (flow a p i t ξ))) = _
    apply intervalIntegral.integral_congr
    intro s _
    simp only [flow_add, sub_add_cancel]
  -- the pointwise integrands
  have hcf : ∀ j, Continuous (fun s : ℝ => flow a p j s ξ) := fun j =>
    (flow_cont a p j).comp (continuous_id.prodMk continuous_const)
  have hcont : ∀ n, Continuous (fun s : ℝ => row A (term a p A G n) i (s, flow a p i s ξ)) := by
    intro n
    have hγ : Continuous (fun s : ℝ => (s, flow a p i s ξ)) := continuous_id.prodMk (hcf i)
    unfold row
    have := hA i 0
    have := hA i 1
    have := term_cont n 0
    have := term_cont n 1
    simp only []
    fun_prop
  have hlim : ∀ s : ℝ, HasSum (fun n => row A (term a p A G n) i (s, flow a p i s ξ))
      (row A (series a p A G) i (s, flow a p i s ξ)) := fun s =>
    row_hasSum a p A G M C term_bound i _
  let bound : ℕ → ℝ → ℝ := fun n s => 2*M*((2*M*|s|)^n / (n.factorial : ℝ) * C)
  have hb : ∀ n s, ‖row A (term a p A G n) i (s, flow a p i s ξ)‖ ≤ bound n s := by
    intro n s
    unfold row
    have e0 := term_bound n 0 s (flow a p i s ξ)
    have e1 := term_bound n 1 s (flow a p i s ξ)
    have a0 := hAM i 0 (flow a p i s ξ)
    have a1 := hAM i 1 (flow a p i s ξ)
    simp only [Real.norm_eq_abs] at *
    calc |A i 0 (flow a p i s ξ) * term a p A G n 0 (s, flow a p i s ξ) +
          A i 1 (flow a p i s ξ) * term a p A G n 1 (s, flow a p i s ξ)|
        ≤ |A i 0 (flow a p i s ξ)| * |term a p A G n 0 (s, flow a p i s ξ)| +
          |A i 1 (flow a p i s ξ)| * |term a p A G n 1 (s, flow a p i s ξ)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ M * ((2*M*|s|)^n / (n.factorial : ℝ) * C) + M * ((2*M*|s|)^n / (n.factorial : ℝ) * C) := by
          gcongr
      _ = bound n s := by simp only [bound]; ring
  have hsum : ∀ s, Summable (fun n => bound n s) := fun s =>
    (((Real.summable_pow_div_factorial (2*M*|s|)).mul_right C).mul_left (2*M))
  have htsum : (fun s => ∑' n, bound n s) = fun s => 2*M*(Real.exp (2*M*|s|) * C) := by
    funext s
    have := ((NormedSpace.expSeries_div_hasSum_exp (2*M*|s|)).mul_right C).mul_left (2*M)
    rw [Real.exp_eq_exp_ℝ]
    exact this.tsum_eq
  have hint : IntervalIntegrable (fun s => ∑' n, bound n s) MeasureTheory.volume 0 t := by
    rw [htsum]
    apply Continuous.intervalIntegrable
    fun_prop
  have hsw := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := t) bound
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun s _ => hb n s))
    (Filter.Eventually.of_forall (fun s _ => hsum s)) hint
    (Filter.Eventually.of_forall (fun s _ => hlim s))
  have hsm := term_summable_aux a p A G M C term_bound i (t, flow a p i t ξ)
  have : series a p A G i (t, flow a p i t ξ) =
      ∑' n, term a p A G n i (t, flow a p i t ξ) := rfl
  rw [this, hsm.tsum_eq_zero_add, h0]
  congr 1
  simp only [hsucc]
  exact hsw.tsum_eq

theorem conj5 (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C)
    (term_cont : ∀ n i, Continuous (term a p A G n i))
    (term_bound : ∀ n i t x, ‖term a p A G n i (t,x)‖ ≤ (2*M * |t|)^n / (n.factorial : ℝ) * C)
    (series_cont : ∀ i, Continuous (series a p A G i)) :
    ∀ i ξ t, HasDerivAt (fun s ↦ series a p A G i (s, flow a p i s ξ))
      (row A (series a p A G) i (t, flow a p i t ξ)) t := by
  intro i ξ t
  have hcf : ∀ j, Continuous (fun s : ℝ => flow a p j s ξ) := fun j =>
    (flow_cont a p j).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun s : ℝ => row A (series a p A G) i (s, flow a p i s ξ)) := by
    have hγ : ∀ j, Continuous (fun s : ℝ => (s, flow a p j s ξ)) := fun j =>
      continuous_id.prodMk (hcf j)
    unfold row
    have := hA i 0
    have := hA i 1
    have := series_cont 0
    have := series_cont 1
    simp only []
    fun_prop
  have h := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (G i ξ)
  have hfun : (fun s ↦ series a p A G i (s, flow a p i s ξ)) =
      fun s => G i ξ + ∫ x in 0..s, row A (series a p A G) i (x, flow a p i x ξ) := by
    funext s
    exact series_char a p A G M C hM0 hC0 hA hAM hG hGC term_cont term_bound series_cont i ξ s
  rw [hfun]
  exact h

theorem conj6 (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C)
    (term_cont : ∀ n i, Continuous (term a p A G n i))
    (term_bound : ∀ n i t x, ‖term a p A G n i (t,x)‖ ≤ (2*M * |t|)^n / (n.factorial : ℝ) * C)
    (series_cont : ∀ i, Continuous (series a p A G i))
    (l r : ℝ) (A₀ : Coeff) (hAA : ∀ i j x, x ∈ Set.Icc l r → A i j x = A₀ i j x) :
    ∀ i t x, x ∈ Set.Icc l r → DifferentiableAt ℝ (series a p A G i) (t,x) →
      fderiv ℝ (series a p A G i) (t,x) (1, velo a p i x) = row A₀ (series a p A G) i (t,x) := by
  intro i t x hx hdiff
  set ξ := flow a p i (-t) x with hξ
  have hflow : flow a p i t ξ = x := by
    rw [hξ, flow_add]; simp [flow_zero]
  have h5 := conj5 a p A G M C hM0 hC0 hA hAM hG hGC term_cont term_bound series_cont i ξ t
  have hd : DifferentiableAt ℝ (series a p A G i) (t, flow a p i t ξ) := by
    rw [hflow]; exact hdiff
  have hγ : HasDerivAt (fun s : ℝ => (s, flow a p i s ξ)) (1, velo a p i (flow a p i t ξ)) t :=
    (hasDerivAt_id t).prodMk (flow_hasDeriv a p i ξ t)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hγ
  have huniq := hcomp.unique h5
  rw [hflow] at huniq
  rw [huniq]
  unfold row
  rw [hAA i 0 x hx, hAA i 1 x hx]


theorem flow_zero_C (a p : ℝ) (i : I) (x : ℝ) : flow a p i 0 x = x := by
  unfold flow; split_ifs <;> simp

theorem flow_comp_C (a p : ℝ) (i : I) (s u x : ℝ) :
    flow a p i s (flow a p i u x) = flow a p i (s+u) x := by
  unfold flow
  split_ifs
  · rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · have : Real.exp (-(s+u)) = Real.exp (-s) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring

theorem flow_cont_C (a p : ℝ) (i : I) (x : ℝ) : Continuous (fun s => flow a p i s x) := by
  unfold flow; split_ifs <;> fun_prop

theorem flow_hasDeriv_C (a p : ℝ) (i : I) (ξ t : ℝ) :
    HasDerivAt (fun s => flow a p i s ξ) (velo a p i (flow a p i t ξ)) t := by
  unfold flow velo
  split_ifs
  · have h : HasDerivAt (fun s : ℝ => -(1+a)*s) (-(1+a)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1+a))
    exact (h.exp.mul_const ξ).congr_deriv (by ring)
  · have h : HasDerivAt (fun s : ℝ => -s) (-1) t := by
      exact (hasDerivAt_id t).neg
    exact ((h.exp.mul_const (ξ - p)).const_add p).congr_deriv (by ring)

theorem conj7_C (a p l r M C : ℝ) (A A₀ : Coeff) (G g : Trace)
    (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hAM : ∀ i j x, |A i j x| ≤ M)
    (hG : ∀ i, Continuous (G i)) (hGC : ∀ i x, |G i x| ≤ C)
    (hAA : ∀ i j x, x ∈ Set.Icc l r → A i j x = A₀ i j x)
    (hGg : ∀ i x, x ∈ Set.Icc l r → G i x = g i x)
    (series_cont : ∀ i, Continuous (series a p A G i))
    (series_char : ∀ i ξ t, series a p A G i (t, flow a p i t ξ)
      = G i ξ + ∫ s in (0:ℝ)..t, row A (series a p A G) i (s, flow a p i s ξ))
    (D : Set (ℝ × ℝ)) (hDc : IsCompact D)
    (hD1 : ∀ z ∈ D, 0 ≤ z.1 ∧ z.2 ∈ Set.Icc l r)
    (hD2 : ∀ z ∈ D, ∀ i s, s ∈ Set.Icc 0 z.1 → (s, flow a p i (s-z.1) z.2) ∈ D)
    (U : Field) (hU : ∀ i, Continuous (U i))
    (hU0 : ∀ i x, (0,x) ∈ D → U i (0,x) = g i x)
    (hUd : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (U i) z ∧
        fderiv ℝ (U i) z (1, velo a p i z.2) = row A₀ U i z) :
    ∀ i z, z ∈ D → U i z = series a p A G i z := by
  set S := series a p A G with hS
  -- continuity of rows along paths
  have rowc : ∀ (V : Field), (∀ i, Continuous (V i)) → ∀ i (q : ℝ → ℝ × ℝ), Continuous q →
      Continuous (fun s => row A V i (q s)) := by
    intro V hV i q hq
    unfold row
    exact (((hA i 0).comp (continuous_snd.comp hq)).mul ((hV 0).comp hq)).add
      (((hA i 1).comp (continuous_snd.comp hq)).mul ((hV 1).comp hq))
  have pathc : ∀ i (x T : ℝ), Continuous (fun s => ((s, flow a p i (s-T) x) : ℝ × ℝ)) := by
    intro i x T
    exact continuous_id.prodMk ((flow_cont_C a p i x).comp (continuous_id.sub continuous_const))
  -- representation of U
  have repU : ∀ i z, z ∈ D → U i z = G i (flow a p i (0 - z.1) z.2)
      + ∫ s in (0:ℝ)..z.1, row A U i (s, flow a p i (s - z.1) z.2) := by
    intro i z hz
    obtain ⟨T, x⟩ := z
    have hT := (hD1 _ hz).1
    simp only at hT
    have hder : ∀ s ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun s => U i (s, flow a p i (s-T) x))
        (row A U i (s, flow a p i (s - T) x)) s := by
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      have hw := hD2 (T,x) hz i s hs
      obtain ⟨hd, hf⟩ := hUd _ hw i
      have h1 : HasDerivAt (fun s' => flow a p i (s'-T) x) (velo a p i (flow a p i (s-T) x)) s :=
        HasDerivAt.comp_sub_const s T (flow_hasDeriv_C a p i x (s - T))
      have h2 : HasDerivAt (fun s' => ((s', flow a p i (s'-T) x) : ℝ × ℝ))
          ((1 : ℝ), velo a p i (flow a p i (s-T) x)) s := (hasDerivAt_id s).prodMk h1
      have h3 := hd.hasFDerivAt.comp_hasDerivAt s h2
      have hmem := (hD1 _ hw).2
      have e : row A₀ U i (s, flow a p i (s-T) x) = row A U i (s, flow a p i (s-T) x) := by
        unfold row
        simp only at hmem
        rw [hAA i 0 _ hmem, hAA i 1 _ hmem]
      have hf' : (fderiv ℝ (U i) (s, flow a p i (s-T) x)) ((1:ℝ), velo a p i (flow a p i (s-T) x))
          = row A U i (s, flow a p i (s-T) x) := by
        have := hf; simp only at this; rw [this, e]
      rw [hf'] at h3
      exact h3
    have hint : IntervalIntegrable (fun s => row A U i (s, flow a p i (s - T) x))
        MeasureTheory.volume 0 T :=
      (rowc U hU i _ (pathc i x T)).intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have hmem0 := hD2 (T,x) hz i 0 ⟨le_refl _, hT⟩
    have hmem0' := (hD1 _ hmem0).2
    have hu0 := hU0 i _ hmem0
    simp only at hmem0'
    have hg := hGg i _ hmem0'
    simp only [sub_self, flow_zero_C] at key
    simp only
    rw [key, hu0, hg]; ring
  -- representation of S
  have repS : ∀ i z, z ∈ D → S i z = G i (flow a p i (0 - z.1) z.2)
      + ∫ s in (0:ℝ)..z.1, row A S i (s, flow a p i (s - z.1) z.2) := by
    intro i z hz
    obtain ⟨T, x⟩ := z
    have h := series_char i (flow a p i (0 - T) x) T
    simp only [flow_comp_C] at h
    have e1 : ∀ s : ℝ, s + (0 - T) = s - T := fun s => by ring
    have e2 : T + (0 - T) = 0 := by ring
    simp only [e1] at h
    simp only [sub_self, flow_zero_C] at h
    exact h
  -- bound on W
  obtain ⟨B0, hB0⟩ := hDc.exists_bound_of_continuousOn
    (f := fun z => U 0 z - S 0 z) (((hU 0).sub (series_cont 0)).continuousOn)
  obtain ⟨B1, hB1⟩ := hDc.exists_bound_of_continuousOn
    (f := fun z => U 1 z - S 1 z) (((hU 1).sub (series_cont 1)).continuousOn)
  set B := max (max B0 B1) 0 with hB
  have hB0' : 0 ≤ B := le_max_right _ _
  have hBd : ∀ i, ∀ z ∈ D, |U i z - S i z| ≤ B := by
    intro i z hz
    fin_cases i
    · have := hB0 z hz; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have := hB1 z hz; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have step : ∀ n : ℕ, ∀ z ∈ D, ∀ i, |U i z - S i z| ≤ (2*M*z.1)^n / (n.factorial : ℝ) * B := by
    intro n
    induction n with
    | zero => intro z hz i; simpa using hBd i z hz
    | succ n ih =>
      intro z hz i
      obtain ⟨T, x⟩ := z
      have hT := (hD1 _ hz).1
      simp only at hT
      have hWi : U i (T,x) - S i (T,x) = ∫ s in (0:ℝ)..T,
          (row A U i (s, flow a p i (s - T) x) - row A S i (s, flow a p i (s - T) x)) := by
        rw [intervalIntegral.integral_sub
          ((rowc U hU i _ (pathc i x T)).intervalIntegrable _ _)
          ((rowc S series_cont i _ (pathc i x T)).intervalIntegrable _ _)]
        have a1 := repU i (T,x) hz
        have a2 := repS i (T,x) hz
        simp only at a1 a2
        rw [a1, a2]; ring
      rw [hWi]
      have hbd : ∀ s ∈ Set.Ioc (0:ℝ) T,
          ‖row A U i (s, flow a p i (s - T) x) - row A S i (s, flow a p i (s - T) x)‖
          ≤ (2*M)^(n+1)/(n.factorial:ℝ) * B * s^n := by
        intro s hs
        have hw := hD2 (T,x) hz i s ⟨hs.1.le, hs.2⟩
        have ih0 := ih _ hw 0
        have ih1 := ih _ hw 1
        simp only at ih0 ih1
        rw [Real.norm_eq_abs]
        have e : row A U i (s, flow a p i (s - T) x) - row A S i (s, flow a p i (s - T) x)
            = A i 0 (flow a p i (s - T) x) * (U 0 (s, flow a p i (s - T) x) - S 0 (s, flow a p i (s - T) x))
            + A i 1 (flow a p i (s - T) x) * (U 1 (s, flow a p i (s - T) x) - S 1 (s, flow a p i (s - T) x)) := by
          unfold row; ring
        rw [e]
        have hb := hAM i 0 (flow a p i (s - T) x)
        have hb' := hAM i 1 (flow a p i (s - T) x)
        have t1 : |A i 0 (flow a p i (s - T) x) * (U 0 (s, flow a p i (s - T) x) - S 0 (s, flow a p i (s - T) x))|
            ≤ M * ((2*M*s)^n / (n.factorial:ℝ) * B) := by
          rw [abs_mul]; exact mul_le_mul hb ih0 (abs_nonneg _) hM0
        have t2 : |A i 1 (flow a p i (s - T) x) * (U 1 (s, flow a p i (s - T) x) - S 1 (s, flow a p i (s - T) x))|
            ≤ M * ((2*M*s)^n / (n.factorial:ℝ) * B) := by
          rw [abs_mul]; exact mul_le_mul hb' ih1 (abs_nonneg _) hM0
        have : (2*M)^(n+1)/(n.factorial:ℝ) * B * s^n = M * ((2*M*s)^n / (n.factorial:ℝ) * B) + M * ((2*M*s)^n / (n.factorial:ℝ) * B) := by
          rw [mul_pow, pow_succ]; ring
        rw [this]
        exact (abs_add_le _ _).trans (add_le_add t1 t2)
      have hint : ∫ s in (0:ℝ)..T, (2*M)^(n+1)/(n.factorial:ℝ) * B * s^n
          = (2*M*T)^(n+1) / ((n+1).factorial : ℝ) * B := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        rw [Nat.factorial_succ, mul_pow]
        push_cast
        have : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      have hi : IntervalIntegrable (fun s : ℝ => (2*M)^(n+1)/(n.factorial:ℝ) * B * s^n)
          MeasureTheory.volume 0 T :=
        (by fun_prop : Continuous (fun s : ℝ => (2*M)^(n+1)/(n.factorial:ℝ) * B * s^n)).intervalIntegrable _ _
      have := intervalIntegral.norm_integral_le_of_norm_le hT
        (Filter.Eventually.of_forall hbd) hi
      rw [hint, Real.norm_eq_abs] at this
      simpa using this
  intro i z hz
  have hlim : Filter.Tendsto (fun n : ℕ => (2*M*z.1)^n / (n.factorial : ℝ) * B)
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2*M*z.1)).mul_const B
  have := ge_of_tendsto' hlim (fun n => step n z hz i)
  have h0 : |U i z - S i z| = 0 := le_antisymm this (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]


theorem clip_memE (l r x : ℝ) (h : l ≤ r) : clip l r x ∈ Set.Icc l r := by
  unfold clip
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clip_eqE (l r x : ℝ) (hx : x ∈ Set.Icc l r) : clip l r x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem clip_contE (l r : ℝ) : Continuous (clip l r) := by
  unfold clip
  fun_prop

theorem bdd_clipE (l r : ℝ) (F : ℝ → ℝ) (hlr : l ≤ r) (hF : ContinuousOn F (Set.Icc l r)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |F (clip l r x)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hF
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  exact (hM _ (clip_memE l r x hlr)).trans (le_max_left _ _)

theorem bdd_clip_ijE (l r : ℝ) (F : I → I → ℝ → ℝ) (hlr : l ≤ r)
    (hF : ∀ i j, ContinuousOn (F i j) (Set.Icc l r)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j x, |F i j (clip l r x)| ≤ M := by
  have h := fun i j => bdd_clipE l r (F i j) hlr (hF i j)
  choose M hM0 hM using h
  refine ⟨∑ i, ∑ j, M i j, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hM0 i j)),
    fun i j x => ?_⟩
  refine (hM i j x).trans ?_
  have h1 : M i j ≤ ∑ j', M i j' :=
    Finset.single_le_sum (f := fun j' => M i j') (fun j' _ => hM0 i j') (Finset.mem_univ j)
  have h2 : ∑ j', M i j' ≤ ∑ i', ∑ j', M i' j' :=
    Finset.single_le_sum (f := fun i' => ∑ j', M i' j')
      (fun i' _ => Finset.sum_nonneg (fun j' _ => hM0 i' j')) (Finset.mem_univ i)
  exact h1.trans h2

theorem coeff_onE (l r : ℝ) (b c d e : I → I → ℝ)
    (hden : ∀ i j x, x ∈ Set.Icc l r → d i j * x + e i j ≠ 0) (i j : I) :
    ContinuousOn (rationalCoeff b c d e i j) (Set.Icc l r) := by
  unfold rationalCoeff
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => hden i j x hx)

theorem coeff_contE (l r : ℝ) (b c d e : I → I → ℝ) (hlr : l ≤ r)
    (hden : ∀ i j x, x ∈ Set.Icc l r → d i j * x + e i j ≠ 0) :
    ∀ i j, Continuous (fun x => rationalCoeff b c d e i j (clip l r x)) := by
  intro i j
  exact (coeff_onE l r b c d e hden i j).comp_continuous (clip_contE l r)
    (fun x => clip_memE l r x hlr)

theorem coeff_bddE (l r : ℝ) (b c d e : I → I → ℝ) (hlr : l ≤ r)
    (hden : ∀ i j x, x ∈ Set.Icc l r → d i j * x + e i j ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j x, |rationalCoeff b c d e i j (clip l r x)| ≤ M :=
  bdd_clip_ijE l r (rationalCoeff b c d e) hlr (coeff_onE l r b c d e hden)

theorem trace_contE (l r : ℝ) (g : Trace) (hlr : l ≤ r)
    (hg : ∀ i, ContinuousOn (g i) (Set.Icc l r)) :
    ∀ i, Continuous (fun x => g i (clip l r x)) := by
  intro i
  exact (hg i).comp_continuous (clip_contE l r) (fun x => clip_memE l r x hlr)

theorem trace_bddE (l r : ℝ) (g : Trace) (hlr : l ≤ r)
    (hg : ∀ i, ContinuousOn (g i) (Set.Icc l r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, |g i (clip l r x)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := bdd_clip_ijE l r (fun i _ => g i) hlr (fun i _ => hg i)
  exact ⟨C, hC0, fun i x => hC i 0 x⟩

theorem velo_onE (a p : ℝ) (i : I) : Continuous (velo a p i) := by
  unfold velo
  split_ifs <;> fun_prop

theorem velo_coeff_onE (l r : ℝ) (a p σ : ℝ) (b c d e : I → I → ℝ)
    (hden : ∀ i j x, x ∈ Set.Icc l r → d i j * x + e i j ≠ 0)
    (hv : ∀ i x, x ∈ Set.Icc l r → velo a p i x ≠ 0) (i j : I) :
    ContinuousOn (fun x => (rationalCoeff b c d e i j x - (if i = j then σ else 0)) / velo a p i x)
      (Set.Icc l r) :=
  ContinuousOn.div ((coeff_onE l r b c d e hden i j).sub continuousOn_const)
    (velo_onE a p i).continuousOn (fun x hx => hv i x hx)

theorem velo_bddE (l r : ℝ) (a p : ℝ) (b c d e : I → I → ℝ) (hlr : l ≤ r)
    (hden : ∀ i j x, x ∈ Set.Icc l r → d i j * x + e i j ≠ 0)
    (hv : ∀ i x, x ∈ Set.Icc l r → velo a p i x ≠ 0) (σ ξ : ℝ) :
    (∀ i j, Continuous (fun s => (rationalCoeff b c d e i j (clip l r (ξ + s))
        - (if i = j then σ else 0)) / velo a p i (clip l r (ξ + s)))) ∧
    ∃ N : ℝ, 0 ≤ N ∧ ∀ i j s, |(rationalCoeff b c d e i j (clip l r (ξ + s))
        - (if i = j then σ else 0)) / velo a p i (clip l r (ξ + s))| ≤ N := by
  have hc : Continuous fun s : ℝ => clip l r (ξ + s) :=
    (clip_contE l r).comp (by fun_prop)
  refine ⟨fun i j => ?_, ?_⟩
  · exact ((velo_coeff_onE l r a p σ b c d e hden hv i j).comp_continuous hc
      (fun s => clip_memE l r _ hlr))
  · obtain ⟨N, hN0, hN⟩ := bdd_clip_ijE l r
      (fun i j x => (rationalCoeff b c d e i j x - (if i = j then σ else 0)) / velo a p i x) hlr
      (velo_coeff_onE l r a p σ b c d e hden hv)
    exact ⟨N, hN0, fun i j s => by simpa [clip] using hN i j (ξ + s)⟩


lemma pow_abs_integral_nonnegD (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    ∫ s in (0:ℝ)..y, |s|^n = y * |y|^n / (n+1) := by
  have : ∫ s in (0:ℝ)..y, |s|^n = ∫ s in (0:ℝ)..y, s^n := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hy] at hs
    simp only [abs_of_nonneg hs.1]
  rw [this, integral_pow, abs_of_nonneg hy]
  simp [pow_succ]
  ring

lemma pow_abs_integralD (n : ℕ) (y : ℝ) :
    ∫ s in (0:ℝ)..y, |s|^n = y * |y|^n / (n+1) := by
  rcases le_total 0 y with hy | hy
  · exact pow_abs_integral_nonnegD n y hy
  · have h1 : ∫ s in (0:ℝ)..y, |s|^n = ∫ s in (0:ℝ)..y, |-s|^n := by
      simp only [abs_neg]
    have h2 := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := y) (fun s : ℝ => |s|^n)
    rw [h1, h2, neg_zero, intervalIntegral.integral_symm,
      pow_abs_integral_nonnegD n (-y) (by linarith)]
    simp [abs_neg]
    ring

lemma abs_integral_boundD {F : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hF : ∀ s, |F s| ≤ c * |s|^n) (y : ℝ) :
    |∫ s in (0:ℝ)..y, F s| ≤ c * (|y|^(n+1) / (n+1)) := by
  have hg : Continuous (fun s : ℝ => c * |s|^n) := by fun_prop
  have hI := pow_abs_integralD n y
  rcases le_total 0 y with hy | hy
  · have := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := y) (f := F)
      (g := fun s : ℝ => c * |s|^n) hy (Filter.Eventually.of_forall (fun s _ => hF s))
      (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hI] at this
    rw [abs_of_nonneg hy] at *
    calc _ ≤ _ := this
      _ = _ := by ring
  · have := intervalIntegral.norm_integral_le_of_norm_le (a := y) (b := 0) (f := F)
      (g := fun s : ℝ => c * |s|^n) hy (Filter.Eventually.of_forall (fun s _ => hF s))
      (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_symm (a := 0) (b := y) (f := F),
      intervalIntegral.integral_symm (a := 0) (b := y), intervalIntegral.integral_const_mul,
      hI] at this
    rw [abs_neg] at this
    rw [abs_of_nonpos hy] at *
    calc _ ≤ _ := this
      _ = _ := by ring

lemma modeTerm_contD (Bc : Coeff) (v : I → ℝ) (hB : ∀ i j, Continuous (Bc i j)) :
    ∀ n i, Continuous (modeTerm Bc v n i) := by
  intro n
  induction n with
  | zero => intro i; exact continuous_const
  | succ n ih =>
    intro i
    have h1 := hB i 0
    have h2 := hB i 1
    have h3 := ih 0
    have h4 := ih 1
    have hF : Continuous (fun s => Bc i 0 s * modeTerm Bc v n 0 s +
        Bc i 1 s * modeTerm Bc v n 1 s) := by fun_prop
    exact intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable _ _) 0

lemma row_boundD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hBN : ∀ i j s, |Bc i j s| ≤ N) (n : ℕ)
    (hn : ∀ j y, |modeTerm Bc v n j y| ≤ (2*N*|y|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|))
    (i : I) (s : ℝ) :
    |Bc i 0 s * modeTerm Bc v n 0 s + Bc i 1 s * modeTerm Bc v n 1 s| ≤
      2 * N * ((2*N*|s|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|)) := by
  have h0 := hn 0 s
  have h1 := hn 1 s
  have hp : 0 ≤ (2*N*|s|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|) := by positivity
  calc _ ≤ |Bc i 0 s * modeTerm Bc v n 0 s| + |Bc i 1 s * modeTerm Bc v n 1 s| := abs_add_le _ _
    _ = |Bc i 0 s| * |modeTerm Bc v n 0 s| + |Bc i 1 s| * |modeTerm Bc v n 1 s| := by
        rw [abs_mul, abs_mul]
    _ ≤ N * ((2*N*|s|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|)) +
        N * ((2*N*|s|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|)) := by
        gcongr
        · exact hBN i 0 s
        · exact hBN i 1 s
    _ = _ := by ring

lemma modeTerm_boundD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hBN : ∀ i j s, |Bc i j s| ≤ N) :
    ∀ n i y, |modeTerm Bc v n i y| ≤ (2*N*|y|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|) := by
  intro n
  induction n with
  | zero =>
    intro i y
    fin_cases i
    · simp [modeTerm]
    · simp [modeTerm]
  | succ n ih =>
    intro i y
    have key : ∀ s, |Bc i 0 s * modeTerm Bc v n 0 s + Bc i 1 s * modeTerm Bc v n 1 s| ≤
        (2 * N * (2 * N) ^ n / (n.factorial : ℝ) * (|v 0| + |v 1|)) * |s|^n := by
      intro s
      refine (row_boundD Bc v N hN hBN n ih i s).trans (le_of_eq ?_)
      rw [mul_pow]; ring
    have hc : 0 ≤ 2 * N * (2 * N) ^ n / (n.factorial : ℝ) * (|v 0| + |v 1|) := by positivity
    have := abs_integral_boundD hc n key y
    show |∫ s in (0:ℝ)..y, Bc i 0 s * modeTerm Bc v n 0 s + Bc i 1 s * modeTerm Bc v n 1 s| ≤ _
    refine this.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma modeTerm_summableD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hBN : ∀ i j s, |Bc i j s| ≤ N) (i : I) (y : ℝ) :
    Summable (fun n => modeTerm Bc v n i y) := by
  have hs : Summable (fun n : ℕ => (2*N*|y|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|)) :=
    (Real.summable_pow_div_factorial _).mul_right _
  exact Summable.of_norm_bounded hs (fun n => by
    rw [Real.norm_eq_abs]; exact modeTerm_boundD Bc v N hN hBN n i y)

lemma modeTerm_zeroD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hBN : ∀ i j s, |Bc i j s| ≤ N) (i : I) :
    ∑' n, modeTerm Bc v n i 0 = v i := by
  rw [(modeTerm_summableD Bc v N hN hBN i 0).tsum_eq_zero_add]
  have : ∀ n, modeTerm Bc v (n+1) i 0 = 0 := by
    intro n; simp [modeTerm]
  simp [this, modeTerm]

lemma Wfun_contD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hB : ∀ i j, Continuous (Bc i j)) (hBN : ∀ i j s, |Bc i j s| ≤ N) (i : I) :
    Continuous (fun y => ∑' n, modeTerm Bc v n i y) := by
  rw [continuous_iff_continuousAt]
  intro y0
  have hT : 0 < |y0| + 1 := by positivity
  have hs : Summable (fun n : ℕ => (2*N*(|y0|+1))^n / (n.factorial : ℝ) * (|v 0| + |v 1|)) :=
    (Real.summable_pow_div_factorial _).mul_right _
  have hc : ContinuousOn (fun y => ∑' n, modeTerm Bc v n i y) (Set.Icc (-(|y0|+1)) (|y0|+1)) := by
    refine continuousOn_tsum (fun n => (modeTerm_contD Bc v hB n i).continuousOn) hs ?_
    intro n y hy
    rw [Real.norm_eq_abs]
    refine (modeTerm_boundD Bc v N hN hBN n i y).trans ?_
    have : |y| ≤ |y0| + 1 := abs_le.mpr hy
    gcongr
  refine hc.continuousAt (Icc_mem_nhds ?_ ?_)
  · have := neg_abs_le y0; linarith
  · have := le_abs_self y0; linarith

lemma Wfun_charD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hB : ∀ i j, Continuous (Bc i j)) (hBN : ∀ i j s, |Bc i j s| ≤ N) (i : I) (y : ℝ) :
    ∑' n, modeTerm Bc v n i y = v i + ∫ s in (0:ℝ)..y,
      (Bc i 0 s * ∑' n, modeTerm Bc v n 0 s + Bc i 1 s * ∑' n, modeTerm Bc v n 1 s) := by
  rw [(modeTerm_summableD Bc v N hN hBN i y).tsum_eq_zero_add]
  have h0 : modeTerm Bc v 0 i y = v i := rfl
  rw [h0]
  congr 1
  have hbd := modeTerm_boundD Bc v N hN hBN
  have hcont := modeTerm_contD Bc v hB
  have hHS : HasSum (fun n => ∫ t in (0:ℝ)..y,
        (Bc i 0 t * modeTerm Bc v n 0 t + Bc i 1 t * modeTerm Bc v n 1 t))
      (∫ t in (0:ℝ)..y, (Bc i 0 t * ∑' n, modeTerm Bc v n 0 t +
        Bc i 1 t * ∑' n, modeTerm Bc v n 1 t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => 2 * N * ((2*N*|y|)^n / (n.factorial : ℝ) * (|v 0| + |v 1|))) ?_ ?_ ?_ ?_ ?_
    · intro n
      have h1 := hB i 0
      have h2 := hB i 1
      have h3 := hcont n 0
      have h4 := hcont n 1
      have : Continuous (fun s => Bc i 0 s * modeTerm Bc v n 0 s +
        Bc i 1 s * modeTerm Bc v n 1 s) := by fun_prop
      exact this.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Real.norm_eq_abs]
      refine (row_boundD Bc v N hN hBN n (hbd n) i t).trans ?_
      have ht' := Set.uIoc_subset_uIcc ht
      rw [Set.mem_uIcc] at ht'
      have : |t| ≤ |y| := by
        rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          cases abs_cases t <;> cases abs_cases y <;> linarith
      gcongr
    · exact Filter.Eventually.of_forall (fun t _ =>
        ((Real.summable_pow_div_factorial _).mul_right _).mul_left _)
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall (fun t _ => ?_)
      have e0 := (modeTerm_summableD Bc v N hN hBN 0 t).hasSum.mul_left (Bc i 0 t)
      have e1 := (modeTerm_summableD Bc v N hN hBN 1 t).hasSum.mul_left (Bc i 1 t)
      exact e0.add e1
  exact hHS.tsum_eq

lemma Wfun_derivD (Bc : Coeff) (v : I → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hB : ∀ i j, Continuous (Bc i j)) (hBN : ∀ i j s, |Bc i j s| ≤ N) (i : I) (y : ℝ) :
    HasDerivAt (fun y => ∑' n, modeTerm Bc v n i y)
      (Bc i 0 y * ∑' n, modeTerm Bc v n 0 y + Bc i 1 y * ∑' n, modeTerm Bc v n 1 y) y := by
  have hF : Continuous (fun s => Bc i 0 s * ∑' n, modeTerm Bc v n 0 s +
      Bc i 1 s * ∑' n, modeTerm Bc v n 1 s) := by
    have h1 := hB i 0
    have h2 := hB i 1
    have h3 := Wfun_contD Bc v N hN hB hBN 0
    have h4 := Wfun_contD Bc v N hN hB hBN 1
    fun_prop
  have hfun : (fun y => ∑' n, modeTerm Bc v n i y) = fun y => v i + ∫ s in (0:ℝ)..y,
      (Bc i 0 s * ∑' n, modeTerm Bc v n 0 s + Bc i 1 s * ∑' n, modeTerm Bc v n 1 s) := by
    funext y; exact Wfun_charD Bc v N hN hB hBN i y
  rw [hfun]
  exact (hF.integral_hasStrictDerivAt 0 y).hasDerivAt.const_add (v i)

lemma clip_contD (l r : ℝ) : Continuous (clip l r) := by
  unfold clip
  fun_prop

lemma clip_memD (l r : ℝ) (hlr : l ≤ r) (x : ℝ) : clip l r x ∈ Set.Icc l r := by
  unfold clip
  exact ⟨le_max_left _ _, max_le hlr (min_le_left _ _)⟩

lemma clip_eqD (l r x : ℝ) (hx : x ∈ Set.Icc l r) : clip l r x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma velo_contD (a p : ℝ) (i : I) : Continuous (velo a p i) := by
  unfold velo
  split_ifs <;> fun_prop

theorem conj8D (a p l r : ℝ) (A₀ : Coeff) (hlr : l ≤ r)
    (hA0 : ∀ i j, ContinuousOn (A₀ i j) (Set.Icc l r)) :
    ∀ (σ ξ : ℝ) (v : I → ℝ), ξ ∈ Set.Icc l r →
      (∀ i x, x ∈ Set.Icc l r → velo a p i x ≠ 0) →
      let B : Coeff := fun i j s ↦
        (A₀ i j (clip l r (ξ+s)) - (if i=j then σ else 0)) /
          velo a p i (clip l r (ξ+s))
      let V : Field := fun i z ↦ Real.exp (σ*z.1) * ∑' n, modeTerm B v n i (z.2-ξ)
      (∀ i x, Summable (fun n ↦ modeTerm B v n i (x-ξ))) ∧
      (∀ i, V i (0,ξ) = v i) ∧
      (∀ i t x, x ∈ Set.Icc l r → DifferentiableAt ℝ (V i) (t,x) ∧
        fderiv ℝ (V i) (t,x) (1,velo a p i x) = row A₀ V i (t,x)) := by
  intro σ ξ v hξ hv B V
  let f : I → I → ℝ → ℝ := fun i j x =>
    (A₀ i j x - (if i=j then σ else 0)) / velo a p i x
  have hf : ∀ i j, ContinuousOn (f i j) (Set.Icc l r) := by
    intro i j
    exact ((hA0 i j).sub continuousOn_const).div (velo_contD a p i).continuousOn
      (fun x hx => hv i x hx)
  have hBf : ∀ i j s, B i j s = f i j (clip l r (ξ+s)) := fun i j s => rfl
  have hBc : ∀ i j, Continuous (B i j) := by
    intro i j
    have : Continuous (fun s => ξ + s) := by fun_prop
    have h2 := (hf i j).comp_continuous ((clip_contD l r).comp this)
      (fun s => clip_memD l r hlr (ξ+s))
    exact h2
  have hC : ∀ i j, ∃ C, ∀ x ∈ Set.Icc l r, ‖f i j x‖ ≤ C := fun i j =>
    isCompact_Icc.exists_bound_of_continuousOn (hf i j)
  choose C hC using hC
  let N : ℝ := ∑ i : I, ∑ j : I, |C i j|
  have hN0 : 0 ≤ N := by positivity
  have hBN : ∀ i j s, |B i j s| ≤ N := by
    intro i j s
    have h1 : |B i j s| ≤ C i j := by
      rw [hBf, ← Real.norm_eq_abs]
      exact hC i j _ (clip_memD l r hlr (ξ+s))
    have h2 : |C i j| ≤ ∑ j : I, |C i j| :=
      Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j : I, |C i j| ≤ N :=
      Finset.single_le_sum (f := fun i => ∑ j : I, |C i j|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    exact h1.trans ((le_abs_self _).trans (h2.trans h3))
  refine ⟨fun i x => modeTerm_summableD B v N hN0 hBN i (x-ξ), ?_, ?_⟩
  · intro i
    simp only [V, mul_zero, Real.exp_zero, one_mul, sub_self]
    exact modeTerm_zeroD B v N hN0 hBN i
  · intro i t x hx
    have hW := Wfun_derivD B v N hN0 hBc hBN i (x-ξ)
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp (σ*z.1))
        ((Real.exp (σ*t) * (σ*1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t,x) := by
      have hl : HasDerivAt (fun u : ℝ => Real.exp (σ*u)) (Real.exp (σ*t) * (σ*1)) t :=
        (Real.hasDerivAt_exp (σ*t)).comp t ((hasDerivAt_id' t).const_mul σ)
      exact hl.comp_hasFDerivAt (t,x) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t,x)))
    have h2 := hW.comp_hasFDerivAt (t,x) ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := (t,x))).sub_const ξ)
    have h3a := h1.mul h2
    have h3 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp (σ*z.1) * ∑' n, modeTerm B v n i (z.2-ξ)) _ (t,x) := h3a
    have hVeq : V i = fun z : ℝ × ℝ => Real.exp (σ*z.1) * ∑' n, modeTerm B v n i (z.2-ξ) := rfl
    rw [hVeq]
    refine ⟨h3.differentiableAt, ?_⟩
    rw [h3.fderiv]
    have hk : ∀ j, B i j (x-ξ) * velo a p i x = A₀ i j x - (if i=j then σ else 0) := by
      intro j
      have hb : B i j (x-ξ) = (A₀ i j x - (if i=j then σ else 0)) / velo a p i x := by
        rw [hBf]
        show f i j (clip l r (ξ + (x-ξ))) = _
        rw [show ξ + (x-ξ) = x by ring, clip_eqD l r x hx]
      rw [hb, div_mul_cancel₀ _ (hv i x hx)]
    have hk0 := hk 0
    have hk1 := hk 1
    simp only [row, V]
    fin_cases i
    · simp [velo] at hk0 hk1 ⊢
      linear_combination (Real.exp (σ * t) * ∑' (n : ℕ), modeTerm B v n 0 (x - ξ)) * hk0 +
        (Real.exp (σ * t) * ∑' (n : ℕ), modeTerm B v n 1 (x - ξ)) * hk1
    · simp [velo] at hk0 hk1 ⊢
      linear_combination (Real.exp (σ * t) * ∑' (n : ℕ), modeTerm B v n 0 (x - ξ)) * hk0 +
        (Real.exp (σ * t) * ∑' (n : ℕ), modeTerm B v n 1 (x - ξ)) * hk1

theorem main_full :
    ∀ (a p l r : ℝ) (b c d e : I → I → ℝ) (g : Trace), l ≤ r →
    (∀ i j x, x ∈ Set.Icc l r → d i j*x+e i j ≠ 0) →
    (∀ i, ContinuousOn (g i) (Set.Icc l r)) →
    let A₀ := rationalCoeff b c d e
    let A : Coeff := fun i j x ↦ A₀ i j (clip l r x)
    let G : Trace := fun i x ↦ g i (clip l r x)
    let S := series a p A G
    (∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ n i t x,
      ‖term a p A G n i (t,x)‖ ≤ (K * |t|)^n / (n.factorial : ℝ) * C) ∧
    (∀ i z, Summable (fun n ↦ term a p A G n i z)) ∧
    (∀ i, Continuous (S i)) ∧
    (∀ i x, S i (0,x) = G i x) ∧
    (∀ i ξ t, HasDerivAt (fun s ↦ S i (s,flow a p i s ξ))
      (row A S i (t,flow a p i t ξ)) t) ∧
    (∀ i t x, x ∈ Set.Icc l r → DifferentiableAt ℝ (S i) (t,x) →
      fderiv ℝ (S i) (t,x) (1,velo a p i x) = row A₀ S i (t,x)) ∧
    (∀ (D : Set (ℝ × ℝ)), IsCompact D →
      (∀ z ∈ D, 0 ≤ z.1 ∧ z.2 ∈ Set.Icc l r) →
      (∀ z ∈ D, ∀ i s, s ∈ Set.Icc 0 z.1 →
        (s,flow a p i (s-z.1) z.2) ∈ D) →
      ∀ U : Field, (∀ i, Continuous (U i)) →
      (∀ i x, (0,x) ∈ D → U i (0,x) = g i x) →
      (∀ z ∈ D, ∀ i, DifferentiableAt ℝ (U i) z ∧
        fderiv ℝ (U i) z (1,velo a p i z.2) = row A₀ U i z) →
      ∀ i z, z ∈ D → U i z = S i z) ∧
    (∀ (σ ξ : ℝ) (v : I → ℝ), ξ ∈ Set.Icc l r →
      (∀ i x, x ∈ Set.Icc l r → velo a p i x ≠ 0) →
      let B : Coeff := fun i j s ↦
        (A₀ i j (clip l r (ξ+s)) - (if i=j then σ else 0)) /
          velo a p i (clip l r (ξ+s))
      let V : Field := fun i z ↦ Real.exp (σ*z.1) * ∑' n, modeTerm B v n i (z.2-ξ)
      (∀ i x, Summable (fun n ↦ modeTerm B v n i (x-ξ))) ∧
      (∀ i, V i (0,ξ) = v i) ∧
      (∀ i t x, x ∈ Set.Icc l r → DifferentiableAt ℝ (V i) (t,x) ∧
        fderiv ℝ (V i) (t,x) (1,velo a p i x) = row A₀ V i (t,x))) := by
  intro a p l r b c d e g hlr hden hgc A₀ A G S
  obtain ⟨M, hM0, hM⟩ := coeff_bddE l r b c d e hlr hden
  obtain ⟨C, hC0, hC⟩ := trace_bddE l r g hlr hgc
  have hA : ∀ i j, Continuous (A i j) := coeff_contE l r b c d e hlr hden
  have hG : ∀ i, Continuous (G i) := trace_contE l r g hlr hgc
  have hAM : ∀ i j x, |A i j x| ≤ M := hM
  have hGC : ∀ i x, |G i x| ≤ C := hC
  have hT := term_cont a p A G M C hM0 hC0 hA hAM hG hGC
  have hB := term_bound a p A G M C hM0 hC0 hA hAM hG hGC
  have hSc := series_cont a p A G M C hM0 hC0 hA hAM hG hGC
  have hch := series_char a p A G M C hM0 hC0 hA hAM hG hGC hT hB hSc
  have hAA : ∀ i j x, x ∈ Set.Icc l r → A i j x = A₀ i j x := by
    intro i j x hx
    show A₀ i j (clip l r x) = A₀ i j x
    rw [clip_eqE l r x hx]
  have hGg : ∀ i x, x ∈ Set.Icc l r → G i x = g i x := by
    intro i x hx
    show g i (clip l r x) = g i x
    rw [clip_eqE l r x hx]
  refine ⟨⟨2*M, C, by linarith, hC0, hB⟩, term_summable a p A G M C hM0 hC0 hA hAM hG hGC,
    hSc, series_zero a p A G, conj5 a p A G M C hM0 hC0 hA hAM hG hGC hT hB hSc,
    conj6 a p A G M C hM0 hC0 hA hAM hG hGC hT hB hSc l r A₀ hAA, ?_, ?_⟩
  · intro D hDc hD1 hD2 U hU hU0 hUd
    exact conj7_C a p l r M C A A₀ G g hM0 hC0 hA hAM hG hGC hAA hGg hSc hch D hDc hD1 hD2 U hU hU0 hUd
  · intro σ ξ v hξ hv
    exact conj8D a p l r A₀ hlr (fun i j => coeff_onE l r b c d e hden i j) σ ξ v hξ hv

end

end OMA.Aux254378

theorem OMA.solution : type_of% @OMA.S_mo_254378.main := OMA.Aux254378.main_full
