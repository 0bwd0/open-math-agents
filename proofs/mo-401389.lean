import OMAStatements.S_mo_401389
import Mathlib

open OMA.S_mo_401389

private noncomputable def mehlerExp (x y s : ℝ) : ℝ :=
  Real.exp ((s ^ 2 * (x ^ 2 + y ^ 2) - 2 * s * x * y) / (1 - s ^ 2))

private noncomputable def finiteMehlerSum (N : ℕ) (x y s : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    s ^ n / (2 ^ n * (n.factorial : ℝ)) * physHermite n x * physHermite n y

private noncomputable def mehlerBracket (N : ℕ) (x y s : ℝ) : ℝ :=
  (1 - s ^ 2) * physHermite (N + 1) x * physHermite (N + 1) y
    + 2 * s * (s * y - x) * physHermite (N + 1) x * physHermite N y
    + 2 * s * (s * x - y) * physHermite N x * physHermite (N + 1) y
    + 2 * (N + 1 : ℝ) * s * (1 - s ^ 2) * physHermite N x * physHermite N y

private noncomputable def normMehler (N : ℕ) (x y s : ℝ) : ℝ :=
  Real.sqrt (1 - s ^ 2) * mehlerExp x y s * finiteMehlerSum N x y s

private noncomputable def normMehlerDeriv (N : ℕ) (x y s : ℝ) : ℝ :=
  -(1 / (2 ^ (N + 1) * (N.factorial : ℝ))) *
    (s ^ N / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s * mehlerBracket N x y s)

private lemma one_sub_sq_pos_of_abs_lt_one {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  have h1 : s ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg s]
  linarith

private lemma abs_lt_one_of_mem_uIcc {t s : ℝ} (ht : |t| < 1) (hs : s ∈ Set.uIcc (0 : ℝ) t) :
    |s| < 1 := by
  rw [Set.mem_uIcc] at hs
  rcases hs with ⟨h0, hst⟩ | ⟨hts, h0⟩
  · rw [abs_of_nonneg h0]
    exact lt_of_le_of_lt hst (lt_of_le_of_lt (le_abs_self t) ht)
  · rw [abs_of_nonpos h0]
    have ht' : -t < 1 := lt_of_le_of_lt (neg_le_abs t) ht
    linarith

private lemma hasDerivAt_sqrt_mul_mehlerExp (x y s : ℝ) (hs : 0 < 1 - s ^ 2) :
    HasDerivAt (fun u => Real.sqrt (1 - u ^ 2) * mehlerExp x y u)
      ((2 * s * (x ^ 2 + y ^ 2) - 2 * x * y * (1 + s ^ 2) - s * (1 - s ^ 2)) /
        ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s) s := by
  have hne : 1 - s ^ 2 ≠ 0 := ne_of_gt hs
  have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hs
  have hsqrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * s)) s := by
    have hpow2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hpow2
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
      (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s :=
    h1.sqrt hne
  have hnum : HasDerivAt (fun u : ℝ => u ^ 2 * (x ^ 2 + y ^ 2) - 2 * u * x * y)
      (2 * s * (x ^ 2 + y ^ 2) - 2 * x * y) s := by
    have ha : HasDerivAt (fun u : ℝ => u ^ 2 * (x ^ 2 + y ^ 2)) (2 * s * (x ^ 2 + y ^ 2)) s := by
      simpa using (hasDerivAt_pow 2 s).mul_const (x ^ 2 + y ^ 2)
    have hb : HasDerivAt (fun u : ℝ => 2 * u * x * y) (2 * x * y) s := by
      have h : (fun u : ℝ => 2 * u * x * y) = fun u => (2 * x * y) * u := by
        ext u; ring
      rw [h]
      simpa using (hasDerivAt_id' s).const_mul (2 * x * y)
    exact ha.fun_sub hb
  have hquot : HasDerivAt
      (fun u : ℝ => (u ^ 2 * (x ^ 2 + y ^ 2) - 2 * u * x * y) / (1 - u ^ 2))
      (((2 * s * (x ^ 2 + y ^ 2) - 2 * x * y) * (1 - s ^ 2) -
        (s ^ 2 * (x ^ 2 + y ^ 2) - 2 * s * x * y) * (-(2 * s))) / (1 - s ^ 2) ^ 2) s :=
    hnum.fun_div h1 hne
  have hexp : HasDerivAt (fun u : ℝ => mehlerExp x y u)
      (mehlerExp x y s *
        (((2 * s * (x ^ 2 + y ^ 2) - 2 * x * y) * (1 - s ^ 2) -
          (s ^ 2 * (x ^ 2 + y ^ 2) - 2 * s * x * y) * (-(2 * s))) / (1 - s ^ 2) ^ 2)) s :=
    hquot.exp
  have hmul := hsqrt.fun_mul hexp
  have hderiv_eq :
      -(2 * s) / (2 * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s +
        Real.sqrt (1 - s ^ 2) * (mehlerExp x y s *
          (((2 * s * (x ^ 2 + y ^ 2) - 2 * x * y) * (1 - s ^ 2) -
            (s ^ 2 * (x ^ 2 + y ^ 2) - 2 * s * x * y) * (-(2 * s))) / (1 - s ^ 2) ^ 2)) =
      (2 * s * (x ^ 2 + y ^ 2) - 2 * x * y * (1 + s ^ 2) - s * (1 - s ^ 2)) /
        ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s := by
    have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs.le
    field_simp [hne, hsqrt_ne]
    rw [hsq]
    ring
  rw [hderiv_eq] at hmul
  exact hmul

private lemma hasDerivAt_normMehler (N : ℕ) (x y s : ℝ) (hs : 0 < 1 - s ^ 2) :
    HasDerivAt (normMehler N x y) (normMehlerDeriv N x y s) s := by
  have hne : 1 - s ^ 2 ≠ 0 := ne_of_gt hs
  have hsqrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs.le
  induction N with
  | zero =>
    have hfun : normMehler 0 x y = fun u => Real.sqrt (1 - u ^ 2) * mehlerExp x y u := by
      ext u
      simp [normMehler, finiteMehlerSum, physHermite]
    rw [hfun]
    convert hasDerivAt_sqrt_mul_mehlerExp x y s hs using 1
    simp only [normMehlerDeriv, mehlerBracket, physHermite, Nat.factorial_zero, Nat.cast_one,
      pow_zero, pow_one, zero_add]
    field_simp [hne, hsqrt_ne]
    ring
  | succ N ih =>
    have hfun : normMehler (N + 1) x y = fun u =>
        normMehler N x y u +
          (Real.sqrt (1 - u ^ 2) * mehlerExp x y u) *
            (u ^ (N + 1) / (2 ^ (N + 1) * ((N + 1).factorial : ℝ)) *
              physHermite (N + 1) x * physHermite (N + 1) y) := by
      ext u
      simp only [normMehler, finiteMehlerSum, Finset.sum_range_succ]
      ring
    rw [hfun]
    have hpow : HasDerivAt
        (fun u : ℝ => u ^ (N + 1) / (2 ^ (N + 1) * ((N + 1).factorial : ℝ)) *
          physHermite (N + 1) x * physHermite (N + 1) y)
        (((N + 1 : ℝ) * s ^ N) / (2 ^ (N + 1) * ((N + 1).factorial : ℝ)) *
          physHermite (N + 1) x * physHermite (N + 1) y) s := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * s ^ N) s := by
        simpa using hasDerivAt_pow (N + 1) s
      have h2 := ((h1.div_const (2 ^ (N + 1) * ((N + 1).factorial : ℝ))).mul_const
        (physHermite (N + 1) x)).mul_const (physHermite (N + 1) y)
      simpa [Nat.cast_add, Nat.cast_one] using h2
    have hterm := (hasDerivAt_sqrt_mul_mehlerExp x y s hs).fun_mul hpow
    have hsum := ih.fun_add hterm
    have hderiv_eq :
        normMehlerDeriv N x y s +
          ((2 * s * (x ^ 2 + y ^ 2) - 2 * x * y * (1 + s ^ 2) - s * (1 - s ^ 2)) /
            ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s *
              (s ^ (N + 1) / (2 ^ (N + 1) * ((N + 1).factorial : ℝ)) *
                physHermite (N + 1) x * physHermite (N + 1) y) +
            Real.sqrt (1 - s ^ 2) * mehlerExp x y s *
              (((N + 1 : ℝ) * s ^ N) / (2 ^ (N + 1) * ((N + 1).factorial : ℝ)) *
                physHermite (N + 1) x * physHermite (N + 1) y)) =
        normMehlerDeriv (N + 1) x y s := by
      have hfac : ((N + 1).factorial : ℝ) = (N + 1 : ℝ) * (N.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hN1_ne : (N + 1 : ℝ) ≠ 0 := by positivity
      have h2N_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
      simp only [normMehlerDeriv, mehlerBracket]
      have hHx : physHermite (N + 2) x =
          2 * x * physHermite (N + 1) x - 2 * (N + 1 : ℝ) * physHermite N x := rfl
      have hHy : physHermite (N + 2) y =
          2 * y * physHermite (N + 1) y - 2 * (N + 1 : ℝ) * physHermite N y := rfl
      rw [hHx, hHy, hfac]
      push_cast
      field_simp [hne, hsqrt_ne, hfac_ne, hN1_ne, h2N_ne]
      rw [hsq]
      ring
    rw [hderiv_eq] at hsum
    exact hsum

private lemma continuousOn_normMehlerDeriv (N : ℕ) (x y t : ℝ) (ht : |t| < 1) :
    ContinuousOn (normMehlerDeriv N x y) (Set.uIcc 0 t) := by
  have h1sub : ∀ s ∈ Set.uIcc (0 : ℝ) t, 1 - s ^ 2 ≠ 0 := fun s hs =>
    ne_of_gt (one_sub_sq_pos_of_abs_lt_one (abs_lt_one_of_mem_uIcc ht hs))
  have hden : ∀ s ∈ Set.uIcc (0 : ℝ) t, (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) ≠ 0 := by
    intro s hs
    have hpos := one_sub_sq_pos_of_abs_lt_one (abs_lt_one_of_mem_uIcc ht hs)
    exact mul_ne_zero (ne_of_gt hpos) (ne_of_gt (Real.sqrt_pos.mpr hpos))
  unfold normMehlerDeriv mehlerExp mehlerBracket
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · apply ContinuousOn.div (continuousOn_id.pow N)
      · exact (continuousOn_const.sub (continuousOn_id.pow 2)).mul
          ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
      · exact hden
    · apply ContinuousOn.rexp
      apply ContinuousOn.div
      · exact ((continuousOn_id.pow 2).mul continuousOn_const).sub
          (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul continuousOn_const)
      · exact continuousOn_const.sub (continuousOn_id.pow 2)
      · exact h1sub
  · apply ContinuousOn.add
    · apply ContinuousOn.add
      · apply ContinuousOn.add
        · exact ((continuousOn_const.sub (continuousOn_id.pow 2)).mul continuousOn_const).mul
            continuousOn_const
        · exact ((((continuousOn_const.mul continuousOn_id).mul
            ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)).mul
            continuousOn_const).mul continuousOn_const)
      · exact ((((continuousOn_const.mul continuousOn_id).mul
          ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)).mul
          continuousOn_const).mul continuousOn_const)
    · exact (((((continuousOn_const.mul continuousOn_id).mul
        (continuousOn_const.sub (continuousOn_id.pow 2))).mul continuousOn_const).mul
        continuousOn_const))

private lemma normMehler_zero (N : ℕ) (x y : ℝ) : normMehler N x y 0 = 1 := by
  unfold normMehler mehlerExp finiteMehlerSum
  have hsum : ∑ n ∈ Finset.range (N + 1),
      (0 : ℝ) ^ n / (2 ^ n * (n.factorial : ℝ)) * physHermite n x * physHermite n y = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [physHermite]
    · intro b _ hb
      simp [zero_pow hb]
    · simp
  rw [hsum]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t ht
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (normMehler N x y) (normMehlerDeriv N x y s) s :=
    fun s hs => hasDerivAt_normMehler N x y s (one_sub_sq_pos_of_abs_lt_one (abs_lt_one_of_mem_uIcc ht hs))
  have hint : IntervalIntegrable (normMehlerDeriv N x y) MeasureTheory.volume 0 t :=
    (continuousOn_normMehlerDeriv N x y t ht).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [normMehler_zero] at hftc
  have hconst : ∫ s in (0 : ℝ)..t, normMehlerDeriv N x y s =
      -(1 / (2 ^ (N + 1) * (N.factorial : ℝ))) *
        ∫ s in (0 : ℝ)..t,
          s ^ N / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s * mehlerBracket N x y s :=
    intervalIntegral.integral_const_mul _ _
  rw [hconst] at hftc
  have hnorm : normMehler N x y t =
      1 - (1 / (2 ^ (N + 1) * (N.factorial : ℝ))) *
        ∫ s in (0 : ℝ)..t,
          s ^ N / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * mehlerExp x y s * mehlerBracket N x y s := by
    linarith
  have ht_pos : 0 < 1 - t ^ 2 := one_sub_sq_pos_of_abs_lt_one ht
  have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
  have hmul : mehlerKernel x y t * (Real.sqrt (1 - t ^ 2) * mehlerExp x y t) = 1 := by
    unfold mehlerKernel mehlerExp
    rw [Real.exp_neg]
    have hexp_ne : Real.exp ((t ^ 2 * (x ^ 2 + y ^ 2) - 2 * t * x * y) / (1 - t ^ 2)) ≠ 0 :=
      Real.exp_ne_zero _
    field_simp [hsqrt_ne, hexp_ne]
  have hstep : finiteMehlerSum N x y t = mehlerKernel x y t * normMehler N x y t := by
    unfold normMehler
    calc
      finiteMehlerSum N x y t = 1 * finiteMehlerSum N x y t := (one_mul _).symm
      _ = (mehlerKernel x y t * (Real.sqrt (1 - t ^ 2) * mehlerExp x y t)) *
            finiteMehlerSum N x y t := by rw [hmul]
      _ = mehlerKernel x y t *
            (Real.sqrt (1 - t ^ 2) * mehlerExp x y t * finiteMehlerSum N x y t) := by ring
  rw [hnorm] at hstep
  simpa [finiteMehlerSum, mehlerExp, mehlerBracket] using hstep
