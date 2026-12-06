import OMAStatements.S_mo_47078
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Set Filter MeasureTheory
open scoped Topology
open OMA.S_mo_47078

namespace ScalarDiffusion

noncomputable section

private theorem left_deriv_nonpos {f : ℝ → ℝ} {d t T : ℝ} (ht : t ∈ Ioc 0 T)
    (hMin : IsMinOn f (Icc 0 T) t) (hDeriv : HasDerivAt f d t) : d ≤ 0 := by
  have hLimits := hasDerivAt_iff_tendsto_slope_left_right.mp hDeriv
  apply le_of_tendsto hLimits.1
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds ht.1).filter_mono (nhdsWithin_le_nhds (s := Iio t))] with s hst hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hMin ⟨hs.le, hst.le.trans ht.2⟩))
    (sub_nonpos.mpr hst.le)

private theorem second_deriv_nonneg {f dx : ℝ → ℝ} {d x : ℝ} (hMin : IsLocalMin f x)
    (hDeriv : ∀ y, HasDerivAt f (dx y) y) (hDeriv2 : HasDerivAt dx d x) : 0 ≤ d := by
  have hZero := hMin.hasDerivAt_eq_zero (hDeriv x)
  have heq : deriv f = dx := funext fun y => (hDeriv y).deriv
  by_contra! hNeg
  have hMax : IsLocalMax f x := isLocalMax_of_deriv_deriv_neg
    (by rw [heq, hDeriv2.deriv]; exact hNeg) (by rw [heq]; exact hZero) (hDeriv x).continuousAt
  have hConst : f =ᶠ[𝓝 x] fun _ : ℝ => f x :=
    (hMin.and hMax).mono fun _ h => le_antisymm h.2 h.1
  have h := hConst.deriv.deriv_eq
  rw [heq, hDeriv2.deriv] at h
  have hz : d = 0 := by simpa using h
  linarith

/-- A strictly positive parabolic residual forces nonnegativity from the initial
and spatial boundary data on a rectangle. The final time may contain a minimum. -/
theorem strict_on_box (u : Jet) (a b c : ℝ → ℝ → ℝ) (T R : ℝ)
    (hA : ∀ t x, 0 ≤ a t x) (hC : ∀ t x, c t x ≤ 0)
    (hIni : ∀ x ∈ Icc (-R) R, 0 ≤ u.value 0 x)
    (hLeft : ∀ t ∈ Icc 0 T, 0 ≤ u.value t (-R))
    (hRight : ∀ t ∈ Icc 0 T, 0 ≤ u.value t R)
    (hStrict : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-R) R, 0 < parabolicResidual u a b c t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, 0 ≤ u.value t x := by
  intro t₀ ht₀ x₀ hx₀
  by_contra! hNeg
  let box := Icc (0 : ℝ) T ×ˢ Icc (-R) R
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨t, x⟩, htx, hMin⟩ := hbox.exists_isMinOn ⟨(t₀, x₀), ⟨ht₀, hx₀⟩⟩ u.continuous.continuousOn
  have hval : u.value t x < 0 := lt_of_le_of_lt (hMin (show (t₀, x₀) ∈ box from ⟨ht₀, hx₀⟩)) hNeg
  have htime : t ∈ Ioc 0 T := by
    refine ⟨lt_of_le_of_ne htx.1.1 ?_, htx.1.2⟩
    intro hz
    subst t
    exact (hIni x htx.2).not_gt hval
  have hspace : x ∈ Ioo (-R) R := by
    refine ⟨lt_of_le_of_ne htx.2.1 ?_, lt_of_le_of_ne htx.2.2 ?_⟩
    · intro hEq
      subst x
      exact (hLeft t htx.1).not_gt hval
    · intro hEq
      subst x
      exact (hRight t htx.1).not_gt hval
  have htMin : IsMinOn (fun s => u.value s x) (Icc 0 T) t :=
    fun s hs => hMin (show (s, x) ∈ box from ⟨hs, htx.2⟩)
  have hxMinOn : IsMinOn (u.value t) (Icc (-R) R) x := fun y hs => hMin (show (t, y) ∈ box from ⟨htx.1, hs⟩)
  have hxMin : IsLocalMin (u.value t) x := hxMinOn.isLocalMin (Icc_mem_nhds hspace.1 hspace.2)
  have ht' := left_deriv_nonpos htime htMin (u.timeDeriv t x)
  have hx' := hxMin.hasDerivAt_eq_zero (u.spaceDeriv t x)
  have hxx' := second_deriv_nonneg hxMin (u.spaceDeriv t) (u.spaceDeriv2 t x)
  have hAxx := mul_nonneg (hA t x) hxx'
  have hCu := mul_nonneg_of_nonpos_of_nonpos (hC t x) hval.le
  have hpos := hStrict t htime x hspace
  unfold parabolicResidual at hpos
  rw [hx', mul_zero] at hpos
  linarith

private theorem exp_linear_deriv (k t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * t)) t := by
  simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul k).exp

private def timeScale (k : ℝ) (u : Jet) : Jet where
  value t x := Real.exp (k * t) * u.value t x
  dt t x := Real.exp (k * t) * (u.dt t x + k * u.value t x)
  dx t x := Real.exp (k * t) * u.dx t x
  dxx t x := Real.exp (k * t) * u.dxx t x
  continuous := (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul u.continuous
  timeDeriv t x := by
    have h := (exp_linear_deriv k t).fun_mul (u.timeDeriv t x)
    have heq : (k * Real.exp (k * t)) * u.value t x + Real.exp (k * t) * u.dt t x =
        Real.exp (k * t) * (u.dt t x + k * u.value t x) := by ring
    simpa only [heq] using h
  spaceDeriv t x := (u.spaceDeriv t x).const_mul _
  spaceDeriv2 t x := (u.spaceDeriv2 t x).const_mul _

private def jetAdd (u v : Jet) : Jet where
  value t x := u.value t x + v.value t x
  dt t x := u.dt t x + v.dt t x
  dx t x := u.dx t x + v.dx t x
  dxx t x := u.dxx t x + v.dxx t x
  continuous := u.continuous.add v.continuous
  timeDeriv t x := (u.timeDeriv t x).add (v.timeDeriv t x)
  spaceDeriv t x := (u.spaceDeriv t x).add (v.spaceDeriv t x)
  spaceDeriv2 t x := (u.spaceDeriv2 t x).add (v.spaceDeriv2 t x)

private def quadratic (ε : ℝ) : Jet where
  value _ x := ε * (1 + x ^ 2)
  dt _ _ := 0
  dx _ x := ε * (2 * x)
  dxx _ _ := ε * 2
  continuous := continuous_const.mul (continuous_const.add (continuous_snd.pow 2))
  timeDeriv t x := hasDerivAt_const t (ε * (1 + x ^ 2))
  spaceDeriv _ x := by
    simpa only [Pi.mul_apply, id_eq, pow_two, two_mul, one_mul, mul_one] using
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_add 1).const_mul ε
  spaceDeriv2 _ x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul 2).const_mul ε

private theorem residual_timeScale (u : Jet) (a b c : ℝ → ℝ → ℝ) (k t x : ℝ) :
    parabolicResidual (timeScale k u) a b (fun s y => c s y + k) t x =
      Real.exp (k * t) * parabolicResidual u a b c t x := by
  simp only [parabolicResidual, timeScale]
  ring

private theorem residual_add (u v : Jet) (a b c : ℝ → ℝ → ℝ) (t x : ℝ) :
    parabolicResidual (jetAdd u v) a b c t x = parabolicResidual u a b c t x + parabolicResidual v a b c t x := by
  simp only [parabolicResidual, jetAdd]
  ring

private theorem barrier_positive (a b c : ℝ → ℝ → ℝ) (A B ε t x : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (ha : a t x ≤ A) (hb : |b t x| ≤ B) (hc : c t x ≤ 0) :
    0 < parabolicResidual (timeScale (2 * A + B + 1) (quadratic ε)) a b c t x := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hAbs : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hBx : b t x * x ≤ B * |x| := by
    calc
      _ ≤ |b t x * x| := le_abs_self _
      _ = |b t x| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg x)
  have hBsq := mul_le_mul_of_nonneg_left hAbs hB
  have hAsq : 0 ≤ 2 * A * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
  have hCsq := mul_nonpos_of_nonpos_of_nonneg hc h1.le
  have hX : 0 < (2 * A + B + 1) * (1 + x ^ 2) - 2 * a t x - 2 * b t x * x -
      c t x * (1 + x ^ 2) := by nlinarith
  have hEq : parabolicResidual (timeScale (2 * A + B + 1) (quadratic ε)) a b c t x =
      Real.exp ((2 * A + B + 1) * t) * ε *
        ((2 * A + B + 1) * (1 + x ^ 2) - 2 * a t x - 2 * b t x * x - c t x * (1 + x ^ 2)) := by
    simp only [parabolicResidual, quadratic, timeScale]
    ring
  rw [hEq]
  exact mul_pos (mul_pos (Real.exp_pos _) hε) hX

/-- Nonnegative initial data remain nonnegative on the whole real line for a
classical scalar parabolic supersolution with bounded coefficients and a lower bound. -/
theorem whole_line_nonnegative (u : Jet) (a b c : ℝ → ℝ → ℝ) (T A B C W : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ha : ∀ t x, 0 ≤ a t x ∧ a t x ≤ A) (hb : ∀ t x, |b t x| ≤ B) (hc : ∀ t x, c t x ≤ C)
    (hBound : ∀ t ∈ Icc 0 T, ∀ x, -W ≤ u.value t x)
    (hIni : ∀ x, 0 ≤ u.value 0 x)
    (hSup : ∀ t ∈ Ioc 0 T, ∀ x, 0 ≤ parabolicResidual u a b c t x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u.value t x := by
  intro t₀ ht₀ x₀
  by_contra! hNeg
  let q := timeScale (-C) u
  let c' := fun t x => c t x + (-C)
  let growth := 2 * A + B + 1
  have hGrowth : 0 ≤ growth := by dsimp [growth]; linarith
  have hc' (t x : ℝ) : c' t x ≤ 0 := by dsimp [c']; linarith [hc t x]
  have hqNeg : q.value t₀ x₀ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hNeg
  let D := Real.exp (growth * t₀) * (1 + x₀ ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  let ε := (-q.value t₀ x₀) / (2 * D)
  have hε : 0 < ε := div_pos (neg_pos.mpr hqNeg) (by positivity)
  let v := jetAdd q (timeScale growth (quadratic ε))
  have hvNeg : v.value t₀ x₀ < 0 := by
    have hcancel : ε * (2 * D) = -q.value t₀ x₀ := div_mul_cancel₀ _ (by positivity)
    have hval : v.value t₀ x₀ = q.value t₀ x₀ + ε * D := by dsimp [v, jetAdd, timeScale, quadratic, D]; ring
    linarith [hcancel, hval]
  let R := |x₀| + W / ε + 1
  have hx : x₀ ∈ Icc (-R) R := by
    have h := div_nonneg hW hε.le
    have hr : |x₀| ≤ R := by dsimp [R]; linarith
    exact abs_le.mp hr
  have hWall : W ≤ ε * (1 + R ^ 2) := by
    have hR : W / ε ≤ R := by dsimp [R]; linarith [abs_nonneg x₀]
    have h := (div_le_iff₀ hε).1 hR
    have hR₂ : R ≤ 1 + R ^ 2 := by nlinarith [sq_nonneg (R - 1), sq_nonneg R]
    exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hR₂ hε.le)
  have hqBound (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : -W ≤ q.value t x := by
    have hExp : Real.exp (-C * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) ht.1)
    calc
      -W ≤ Real.exp (-C * t) * (-W) := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hExp (neg_nonpos.mpr hW)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBound t ht x) (Real.exp_pos _).le
  have hWall' (t : ℝ) (ht : t ∈ Icc 0 T) : W ≤ Real.exp (growth * t) * (ε * (1 + R ^ 2)) := by
    refine hWall.trans ?_
    have hExp := Real.one_le_exp_iff.mpr (mul_nonneg hGrowth ht.1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (show 0 ≤ ε * (1 + R ^ 2) by positivity)
  have hLeft (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ v.value t (-R) := by
    change 0 ≤ q.value t (-R) + Real.exp (growth * t) * (ε * (1 + (-R) ^ 2))
    rw [neg_sq]
    linarith [hqBound t ht (-R), hWall' t ht]
  have hRight (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ v.value t R := by
    change 0 ≤ q.value t R + Real.exp (growth * t) * (ε * (1 + R ^ 2))
    linarith [hqBound t ht R, hWall' t ht]
  have hvInit (x : ℝ) (_hx : x ∈ Icc (-R) R) : 0 ≤ v.value 0 x := by
    change 0 ≤ Real.exp (-C * 0) * u.value 0 x + Real.exp (growth * 0) * (ε * (1 + x ^ 2))
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hIni x)) (by positivity)
  have hvStrict (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (_hx : x ∈ Ioo (-R) R) :
      0 < parabolicResidual v a b c' t x := by
    rw [show v = jetAdd q (timeScale growth (quadratic ε)) from rfl, residual_add]
    have hq : 0 ≤ parabolicResidual q a b c' t x := by
      rw [show q = timeScale (-C) u from rfl, show c' = (fun s y => c s y + -C) from rfl, residual_timeScale]
      exact mul_nonneg (Real.exp_pos _).le (hSup t ht x)
    exact add_pos_of_nonneg_of_pos hq (barrier_positive a b c' A B ε t x hA hB hε (ha t x).2 (hb t x) (hc' t x))
  exact hvNeg.not_ge (strict_on_box v a b c' T R (fun t x => (ha t x).1) hc' hvInit hLeft hRight hvStrict t₀ ht₀ x₀ hx)

/-- Product differentiation gives the linear parabolic equation for curvature. -/
private theorem curvature_equation (v w a : Jet) (T : ℝ)
    (hForward : ∀ t ∈ Icc 0 T, ∀ x, v.dt t x = a.value t x * w.value t x)
    (hMixed : ∀ t ∈ Icc 0 T, ∀ x, w.dt t x = deriv (deriv (v.dt t)) x) :
    ∀ t ∈ Ioc 0 T, ∀ x, parabolicResidual w a.value (fun s y => 2 * a.dx s y) a.dxx t x = 0 := by
  intro t ht x
  have hmem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hEq : v.dt t = fun y => a.value t y * w.value t y := funext (hForward t hmem)
  have hDeriv : deriv (fun y => a.value t y * w.value t y) = fun y =>
      a.dx t y * w.value t y + a.value t y * w.dx t y := by
    funext y
    exact ((a.spaceDeriv t y).fun_mul (w.spaceDeriv t y)).deriv
  have hSecond := (((a.spaceDeriv2 t x).fun_mul (w.spaceDeriv t x)).fun_add
      ((a.spaceDeriv t x).fun_mul (w.spaceDeriv2 t x))).deriv
  unfold parabolicResidual
  rw [hMixed t hmem x, hEq, hDeriv, hSecond]
  ring

/-- The classical forward solution started at a smooth convex terminal payoff has
nonnegative spatial curvature and stays convex in the state. -/
theorem convexity_of_max_diffusion (v w a : Jet) (T A B C W : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (ha : ∀ t x, 0 ≤ a.value t x ∧ a.value t x ≤ A)
    (hb : ∀ t x, |2 * a.dx t x| ≤ B) (hc : ∀ t x, a.dxx t x ≤ C)
    (hBound : ∀ t ∈ Icc 0 T, ∀ x, -W ≤ w.value t x)
    (hIni : ∀ x, 0 ≤ v.dxx 0 x)
    (hCurvature : ∀ t x, w.value t x = v.dxx t x)
    (hForward : ∀ t ∈ Icc 0 T, ∀ x, v.dt t x = a.value t x * v.dxx t x)
    (hMixed : ∀ t ∈ Icc 0 T, ∀ x, w.dt t x = deriv (deriv (v.dt t)) x) :
    ∀ t ∈ Icc 0 T, (∀ x, 0 ≤ v.dxx t x) ∧ ConvexOn ℝ univ (v.value t) := by
  have hIniW (x : ℝ) : 0 ≤ w.value 0 x := by rw [hCurvature]; exact hIni x
  have hForwardW (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : v.dt t x = a.value t x * w.value t x := by
    rw [hCurvature]; exact hForward t ht x
  have hSup (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) :
      0 ≤ parabolicResidual w a.value (fun s y => 2 * a.dx s y) a.dxx t x :=
    (curvature_equation v w a T hForwardW hMixed t ht x).ge
  have hn := whole_line_nonnegative w a.value (fun t x => 2 * a.dx t x) a.dxx T A B C W
    hA hB hC hW ha hb hc hBound hIniW hSup
  intro t ht
  have hPos (x : ℝ) : 0 ≤ v.dxx t x := (hCurvature t x) ▸ hn t ht x
  refine ⟨hPos, ?_⟩
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := v.dx t) (f'' := v.dxx t) convex_univ
  · exact (continuous_iff_continuousAt.mpr fun x => (v.spaceDeriv t x).continuousAt).continuousOn
  · exact fun x _ => (v.spaceDeriv t x).hasDerivWithinAt
  · exact fun x _ => (v.spaceDeriv2 t x).hasDerivWithinAt
  · exact fun x _ => hPos x

/-- The maximal coefficient also attains the Bellman Hamiltonian pointwise. -/
theorem greatest_hamiltonian {U : Type*} (v a : Jet) (T : ℝ)
    (variance : U → ℝ → ℝ → ℝ) (best : ℝ → ℝ → U)
    (hPos : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v.dxx t x)
    (hForward : ∀ t ∈ Icc 0 T, ∀ x, v.dt t x = a.value t x * v.dxx t x)
    (hBest : ∀ t x, a.value t x = variance (best t x) t x)
    (hBound : ∀ u t x, variance u t x ≤ a.value t x) :
    ∀ t ∈ Icc 0 T, ∀ x, IsGreatest (range fun u => variance u t x * v.dxx t x) (v.dt t x) := by
  intro t ht x
  rw [hForward t ht x]
  refine ⟨⟨best t x, congrArg (fun coefficient => coefficient * v.dxx t x) (hBest t x).symm⟩, ?_⟩
  rintro y ⟨u, rfl⟩
  exact mul_le_mul_of_nonneg_right (hBound u t x) (hPos t ht x)

/-- Given the Itô expectation identity, the maximal variance policy attains the value
and bounds the expected payoff over all competing policies. -/
theorem verify_max_variance {Ω U P : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v a : Jet) (T x₀ : ℝ)
    (variance : U → ℝ → ℝ → ℝ) (best : ℝ → ℝ → U)
    (position : P → ℝ → Ω → ℝ) (action : P → ℝ → Ω → U)
    (score : P → ℝ) (p₀ : P)
    (hPos : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v.dxx t x)
    (hForward : ∀ t ∈ Icc 0 T, ∀ x, v.dt t x = a.value t x * v.dxx t x)
    (hBest : ∀ t x, a.value t x = variance (best t x) t x)
    (hBound : ∀ u t x, variance u t x ≤ a.value t x)
    (hPolicy : ∀ t ω, action p₀ t ω = best (T - t) (position p₀ t ω))
    (hIto : ∀ p, score p = v.value T x₀ + ∫ t in Icc 0 T, ∫ ω,
      calendarResidual v T t (position p t ω) (variance (action p t ω) (T - t) (position p t ω)) ∂μ) :
    score p₀ = v.value T x₀ ∧ ∀ p, score p ≤ score p₀ := by
  have hTime (t : ℝ) (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hRes (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (u : U) :
      calendarResidual v T t x (variance u (T - t) x) =
        (variance u (T - t) x - a.value (T - t) x) * v.dxx (T - t) x := by
    unfold calendarResidual
    rw [hForward _ (hTime t ht) x]
    ring
  have hEq : score p₀ = v.value T x₀ := by
    rw [hIto p₀]
    have hZero : (∫ t in Icc 0 T, ∫ ω, calendarResidual v T t (position p₀ t ω)
        (variance (action p₀ t ω) (T - t) (position p₀ t ω)) ∂μ) = 0 := by
      calc
        _ = ∫ _t in Icc 0 T, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro t ht
          have hFun : (fun ω => calendarResidual v T t (position p₀ t ω)
              (variance (action p₀ t ω) (T - t) (position p₀ t ω))) = fun _ : Ω => (0 : ℝ) := by
            funext ω
            rw [hRes t ht, hPolicy, ← hBest, sub_self, zero_mul]
          simp [hFun]
        _ = _ := by simp
    rw [hZero, add_zero]
  refine ⟨hEq, fun p => ?_⟩
  rw [hEq, hIto p]
  have hInt : (∫ t in Icc 0 T, ∫ ω, calendarResidual v T t (position p t ω)
      (variance (action p t ω) (T - t) (position p t ω)) ∂μ) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Icc
    intro t ht
    apply integral_nonpos
    intro ω
    change calendarResidual v T t (position p t ω)
      (variance (action p t ω) (T - t) (position p t ω)) ≤ 0
    rw [hRes t ht]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hBound _ _ _)) (hPos _ (hTime t ht) _)
  linarith

/-- The exact quadratic payoff for a constant action, using the centered first and
second moments of the Brownian increment. -/
theorem constant_action_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Integrable Z μ)
    (hZ2 : Integrable (fun ω => Z ω ^ 2) μ) (t x u : ℝ)
    (hMean : (∫ ω, Z ω ∂μ) = 0) (hSecond : (∫ ω, Z ω ^ 2 ∂μ) = t) :
    (∫ ω, (x + exampleVol u * Z ω) ^ 2 ∂μ) = exampleValue x t u := by
  have hEq : (fun ω => (x + exampleVol u * Z ω) ^ 2) = fun ω =>
      (x ^ 2 + (2 * x * exampleVol u) * Z ω) + exampleVol u ^ 2 * Z ω ^ 2 := by
    funext ω
    ring
  have hFirst : Integrable (fun ω => (2 * x * exampleVol u) * Z ω) μ := hZ.const_mul _
  have hSq : Integrable (fun ω => exampleVol u ^ 2 * Z ω ^ 2) μ := hZ2.const_mul _
  have hConst : Integrable (fun _ : Ω => x ^ 2) μ := integrable_const _
  have hFirstTwo : Integrable (fun ω => x ^ 2 + (2 * x * exampleVol u) * Z ω) μ := hConst.add hFirst
  rw [hEq, integral_add hFirstTwo hSq, integral_add hConst hFirst, integral_const,
    integral_const_mul, integral_const_mul, hMean, hSecond]
  simp [exampleValue, mul_comm]

/-- A convex control set and a convex terminal payoff can have a strictly interior optimum. -/
theorem interior_action (t x : ℝ) (ht : 0 < t) :
    (∀ u ∈ Icc (-1 : ℝ) 1, exampleValue x t u ≤ exampleValue x t 0) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, exampleValue x t u = exampleValue x t 0 ↔ u = 0) ∧
    exampleValue x t (-1) = x ^ 2 ∧ exampleValue x t 1 = x ^ 2 ∧ exampleValue x t 0 = x ^ 2 + t := by
  have hZero : exampleValue x t 0 = x ^ 2 + t := by norm_num [exampleValue, exampleVol]
  have hS (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : 0 ≤ exampleVol u ∧ exampleVol u ≤ 1 := by
    have h := (sq_le_one_iff_abs_le_one u).2 (abs_le.mpr hu)
    unfold exampleVol
    exact ⟨sub_nonneg.mpr h, sub_le_self _ (sq_nonneg u)⟩
  refine ⟨?_, ?_, by norm_num [exampleValue, exampleVol], by norm_num [exampleValue, exampleVol], hZero⟩
  · intro u hu
    have h := (sq_le_sq₀ (hS u hu).1 zero_le_one).2 (hS u hu).2
    rw [hZero, exampleValue]
    have h' := mul_le_mul_of_nonneg_left h ht.le
    linarith
  · intro u hu
    refine ⟨fun heq => ?_, by rintro rfl; rfl⟩
    have hMul : t * exampleVol u ^ 2 = t * 1 := by
      rw [hZero, exampleValue] at heq
      linarith
    have hSq : exampleVol u ^ 2 = 1 := mul_left_cancel₀ ht.ne' hMul
    have h₁ : exampleVol u = 1 := by nlinarith [hS u hu, sq_nonneg (exampleVol u - 1)]
    unfold exampleVol at h₁
    have hz : u ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hz


private theorem classical_convexity (v w a : Jet) (T A B C W : ℝ)
    (h : ClassicalDiffusion v w a T A B C W) :
    ∀ t ∈ Icc 0 T, (∀ x, 0 ≤ v.dxx t x) ∧ ConvexOn ℝ univ (v.value t) :=
  convexity_of_max_diffusion v w a T A B C W h.nonnegA h.nonnegB h.nonnegC h.nonnegW
    h.diffusionBound h.firstBound h.secondBound h.curvatureBound h.initialCurvature h.curvature h.forward h.mixed

end

end ScalarDiffusion

theorem OMA.solution : type_of% @OMA.S_mo_47078.main := by
  refine ⟨ScalarDiffusion.classical_convexity, ?_, ?_, ScalarDiffusion.interior_action⟩
  · intro Ω U P _ μ _ v w a T A B C W x₀ hd variance best position action score p₀ hBest hBound hPolicy hIto
    have hPos : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v.dxx t x :=
      fun t ht => (ScalarDiffusion.classical_convexity v w a T A B C W hd t ht).1
    exact ⟨ScalarDiffusion.greatest_hamiltonian v a T variance best hPos hd.forward hBest hBound,
      ScalarDiffusion.verify_max_variance μ v a T x₀ variance best position action score p₀
        hPos hd.forward hBest hBound hPolicy hIto⟩
  · intro Ω _ μ _ Z t x u hZ hZ2 hMean hSecond
    exact ScalarDiffusion.constant_action_expectation μ Z hZ hZ2 t x u hMean hSecond
