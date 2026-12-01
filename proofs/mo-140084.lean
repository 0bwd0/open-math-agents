import OMAStatements.S_mo_140084
import Mathlib

open OMA.S_mo_140084 MeasureTheory

private lemma log_neg_exp_eq (x : ℝ) :
    Complex.log (-Complex.exp (-2 * Complex.I * Real.pi * x)) =
      ((Real.pi - 2 * Real.pi * Int.fract x : ℝ) : ℂ) * Complex.I := by
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  have hexp :
      -Complex.exp (-2 * Complex.I * Real.pi * x) =
        Complex.exp (((Real.pi - 2 * Real.pi * Int.fract x : ℝ) : ℂ) * Complex.I) := by
    have h1 : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
    have h2 :
        -Complex.exp (-2 * Complex.I * Real.pi * x) =
          Complex.exp (Real.pi * Complex.I + (-2 * Complex.I * Real.pi * x)) := by
      rw [Complex.exp_add, ← h1]
      ring
    rw [h2]
    have hsplit :
        Real.pi * Complex.I + (-2 * Complex.I * Real.pi * (x : ℂ)) =
          ((Real.pi - 2 * Real.pi * Int.fract x : ℝ) : ℂ) * Complex.I +
            ((-⌊x⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hxC : (x : ℂ) = ((⌊x⌋ : ℤ) : ℂ) + ((Int.fract x : ℝ) : ℂ) := by
        exact_mod_cast hx
      rw [hxC]
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  apply Complex.log_exp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    have hlt : Int.fract x < 1 := Int.fract_lt_one x
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    have hnn : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith

private lemma part1_pointwise (x : ℝ) :
    F x = ((Int.fract x : ℝ) : ℂ) ∧ I_part x = ((⌊x⌋ : ℤ) : ℂ) := by
  have hF : F x = ((Int.fract x : ℝ) : ℂ) := by
    unfold F
    rw [log_neg_exp_eq x]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  refine ⟨hF, ?_⟩
  have hI : I_part x = (x : ℂ) - F x := by
    unfold I_part F
    ring
  rw [hI, hF]
  have hx : x - Int.fract x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
  exact_mod_cast hx

private lemma F_branch_eq (k : ℤ) (x : ℝ) :
    F_branch k x = ((Int.fract x : ℝ) : ℂ) - (k : ℂ) := by
  have h : F_branch k x = F x - (k : ℂ) := by
    unfold F_branch F
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [h, (part1_pointwise x).1]

private lemma part2_q1b :
    ∃ (f : ℂ → ℂ) (k : ℤ) (a b : ℝ), Continuous f ∧
      ∀ m : ℤ,
        (∫ x in a..b, f (F_branch k x)) - (∫ x in a..b, f ((Int.fract x : ℝ) : ℂ)) ≠ (m : ℂ) := by
  refine ⟨id, 1, 0, 1 / 2, continuous_id, ?_⟩
  have h1 :
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), F_branch 1 x =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ((x : ℂ) - 1) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    rw [F_branch_eq, Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩]
    simp
  have h2 :
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ((Int.fract x : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (x : ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    dsimp only
    rw [Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩]
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) - 1) volume (0 : ℝ) (1 / 2 : ℝ) :=
    (Complex.continuous_ofReal.sub continuous_const).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ => (x : ℂ)) volume (0 : ℝ) (1 / 2 : ℝ) :=
    Complex.continuous_ofReal.intervalIntegrable _ _
  intro m hm
  simp only [id_eq] at hm
  rw [h1, h2, ← intervalIntegral.integral_sub hint1 hint2] at hm
  have hsub : (fun x : ℝ => ((x : ℂ) - 1) - (x : ℂ)) = fun _ => (-1 : ℂ) := by
    ext x
    ring
  rw [hsub, intervalIntegral.integral_const] at hm
  have hre := congrArg Complex.re hm
  simp at hre
  have h2m : (2 * m : ℝ) = -1 := by linarith
  have h2mZ : (2 * m : ℤ) = -1 := by exact_mod_cast h2m
  omega

private lemma floor_eq_on_Ico (n : ℤ) {x : ℝ} (hx : x ∈ Set.Ico (n : ℝ) ((n + 1 : ℤ) : ℝ)) :
    ⌊x⌋ = n := by
  rw [Int.floor_eq_iff]
  refine ⟨hx.1, ?_⟩
  have h := hx.2
  push_cast at h
  exact h

private lemma integral_I_part_unit (f : ℂ → ℂ) (n : ℤ) :
    ∫ x in (n : ℝ)..((n + 1 : ℤ) : ℝ), f (I_part x) = f (n : ℂ) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [intervalIntegral.integral_congr_Ioo_of_le hle
    (g := fun _ => f (n : ℂ)) (fun x hx => by
      rw [(part1_pointwise x).2, floor_eq_on_Ico n ⟨hx.1.le, hx.2⟩])]
  rw [intervalIntegral.integral_const]
  push_cast
  simp

private lemma intervalIntegrable_I_part_unit (f : ℂ → ℂ) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => f (I_part x)) volume (n : ℝ) ((n + 1 : ℤ) : ℝ) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hc : IntervalIntegrable (fun _ : ℝ => f (n : ℂ)) volume (n : ℝ) ((n + 1 : ℤ) : ℝ) :=
    intervalIntegrable_const
  refine hc.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ ((n + 1 : ℤ) : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hxn hx
  rw [Set.uIoc_of_le hle] at hx
  have hxIco : x ∈ Set.Ico (n : ℝ) ((n + 1 : ℤ) : ℝ) :=
    ⟨hx.1.le, lt_of_le_of_ne hx.2 hxn⟩
  rw [(part1_pointwise x).2, floor_eq_on_Ico n hxIco]

private lemma part3_finite_sum (f : ℂ → ℂ) (a b : ℤ) (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), f (I_part x) = ∑ n ∈ Finset.Ico a b, f (n : ℂ) := by
  let N : ℕ := (b - a).toNat
  have hN : (a : ℤ) + (N : ℤ) = b := by omega
  let seq : ℕ → ℝ := fun k => ((a + (k : ℤ) : ℤ) : ℝ)
  have hsum :
      ∑ k ∈ Finset.range N, ∫ x in seq k..seq (k + 1), f (I_part x) =
        ∫ x in seq 0..seq N, f (I_part x) := by
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro k _
    have hstep : seq (k + 1) = (((a + (k : ℤ)) + 1 : ℤ) : ℝ) := by
      dsimp [seq]
      push_cast
      ring
    rw [hstep]
    exact intervalIntegrable_I_part_unit f (a + (k : ℤ))
  have h0 : seq 0 = (a : ℝ) := by simp [seq]
  have h1 : seq N = (b : ℝ) := by
    dsimp [seq]
    exact_mod_cast hN
  rw [← h0, ← h1, ← hsum]
  have hterm : ∀ k ∈ Finset.range N,
      ∫ x in seq k..seq (k + 1), f (I_part x) = f (((a + (k : ℤ) : ℤ) : ℂ)) := by
    intro k _
    have hstep : seq (k + 1) = (((a + (k : ℤ)) + 1 : ℤ) : ℝ) := by
      dsimp [seq]
      push_cast
      ring
    rw [hstep]
    exact integral_I_part_unit f (a + (k : ℤ))
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun (k : ℕ) _ => a + (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n - a).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro k _
    rfl

private lemma part4_infinite_sum (f : ℂ → ℂ) (a : ℤ)
    (hs : Summable (fun n : ℕ => ‖f ((a + n : ℤ) : ℂ)‖)) :
    ∫ x in Set.Ici (a : ℝ), f (I_part x) = ∑' n : ℕ, f ((a + n : ℤ) : ℂ) := by
  let s : ℕ → Set ℝ := fun n => Set.Ico ((a + (n : ℤ) : ℤ) : ℝ) ((a + (n : ℤ) + 1 : ℤ) : ℝ)
  have hIci : Set.Ici (a : ℝ) = ⋃ n : ℕ, s n := by
    ext x
    simp only [Set.mem_Ici, Set.mem_iUnion, s, Set.mem_Ico]
    constructor
    · intro hx
      have hfl : a ≤ ⌊x⌋ := Int.le_floor.mpr hx
      refine ⟨(⌊x⌋ - a).toNat, ?_, ?_⟩
      · have h1 : (a + ((⌊x⌋ - a).toNat : ℤ) : ℤ) = ⌊x⌋ := by omega
        rw [h1]
        exact Int.floor_le x
      · have h2 : (a + ((⌊x⌋ - a).toNat : ℤ) + 1 : ℤ) = ⌊x⌋ + 1 := by omega
        rw [h2]
        push_cast
        exact Int.lt_floor_add_one x
    · rintro ⟨n, hn, _⟩
      have hle : (a : ℝ) ≤ ((a + (n : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : a ≤ a + (n : ℤ))
      exact hle.trans hn
  have hm : ∀ n : ℕ, MeasurableSet (s n) := fun _ => measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hi : ⌊x⌋ = a + (i : ℤ) := floor_eq_on_Ico (a + (i : ℤ)) hxi
    have hj : ⌊x⌋ = a + (j : ℤ) := floor_eq_on_Ico (a + (j : ℤ)) hxj
    exact hij (by omega)
  have hvol : ∀ n : ℕ, volume (s n) = 1 := by
    intro n
    dsimp [s]
    rw [Real.volume_Ico]
    have hsub : ((a + (n : ℤ) + 1 : ℤ) : ℝ) - ((a + (n : ℤ) : ℤ) : ℝ) = 1 := by
      push_cast; ring
    rw [hsub, ENNReal.ofReal_one]
  have hint_n : ∀ n : ℕ, IntegrableOn (fun x : ℝ => f (I_part x)) (s n) volume := by
    intro n
    have hconst : IntegrableOn (fun _ : ℝ => f ((a + (n : ℤ) : ℤ) : ℂ)) (s n) volume :=
      integrableOn_const (hs := by rw [hvol n]; exact ENNReal.one_ne_top)
    refine hconst.congr_fun (fun x hx => ?_) (hm n)
    rw [(part1_pointwise x).2, floor_eq_on_Ico (a + (n : ℤ)) hx]
  have hint_norm : ∀ n : ℕ, ∫ x in s n, ‖f (I_part x)‖ = ‖f ((a + (n : ℤ) : ℤ) : ℂ)‖ := by
    intro n
    have hcongr :
        ∫ x in s n, ‖f (I_part x)‖ = ∫ _ in s n, ‖f ((a + (n : ℤ) : ℤ) : ℂ)‖ := by
      refine setIntegral_congr_fun (hm n) (fun x hx => ?_)
      rw [(part1_pointwise x).2, floor_eq_on_Ico (a + (n : ℤ)) hx]
    rw [hcongr, setIntegral_const, Measure.real, hvol n]
    simp
  have hint_val : ∀ n : ℕ, ∫ x in s n, f (I_part x) = f ((a + (n : ℤ) : ℤ) : ℂ) := by
    intro n
    have hcongr :
        ∫ x in s n, f (I_part x) = ∫ _ in s n, f ((a + (n : ℤ) : ℤ) : ℂ) := by
      refine setIntegral_congr_fun (hm n) (fun x hx => ?_)
      rw [(part1_pointwise x).2, floor_eq_on_Ico (a + (n : ℤ)) hx]
    rw [hcongr, setIntegral_const, Measure.real, hvol n]
    simp
  have hfi : IntegrableOn (fun x : ℝ => f (I_part x)) (⋃ n : ℕ, s n) volume := by
    apply integrableOn_iUnion_of_summable_integral_norm hint_n
    simpa [hint_norm] using hs
  rw [hIci, integral_iUnion hm hdisj hfi]
  simp_rw [hint_val]

private lemma part5_deriv (x : ℝ) (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    HasDerivAt F 1 x ∧ HasDerivAt I_part 0 x := by
  let m : ℤ := ⌊x⌋
  have hlt1 : (m : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hx m))
  have hlt2 : x < ((m + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one x
  have hmem : Set.Ioo (m : ℝ) ((m + 1 : ℤ) : ℝ) ∈ nhds x := Ioo_mem_nhds hlt1 hlt2
  have hI_ev : I_part =ᶠ[nhds x] fun _ : ℝ => (m : ℂ) := by
    filter_upwards [hmem] with y hy
    rw [(part1_pointwise y).2, floor_eq_on_Ico m ⟨hy.1.le, hy.2⟩]
  have hF_ev : F =ᶠ[nhds x] fun y : ℝ => (y : ℂ) - (m : ℂ) := by
    filter_upwards [hmem] with y hy
    rw [(part1_pointwise y).1]
    have hfl : ⌊y⌋ = m := floor_eq_on_Ico m ⟨hy.1.le, hy.2⟩
    have hfr : Int.fract y = y - (m : ℝ) := by
      rw [Int.fract, hfl]
    rw [hfr]
    push_cast
    rfl
  constructor
  · have hd : HasDerivAt (fun y : ℝ => (y : ℂ) - (m : ℂ)) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (m : ℂ)
    exact hd.congr_of_eventuallyEq hF_ev
  · exact (hasDerivAt_const x (m : ℂ)).congr_of_eventuallyEq hI_ev

theorem OMA.solution : type_of% @OMA.S_mo_140084.main := by
  refine ⟨part1_pointwise, ?_, part2_q1b, part3_finite_sum, part4_infinite_sum, part5_deriv⟩
  intro f a b
  congr 1
  ext x
  rw [(part1_pointwise x).1]
