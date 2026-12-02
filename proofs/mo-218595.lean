import OMAStatements.S_mo_218595
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218595.main) := by
  intro h
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 - Real.exp (-x)) (Real.exp (-x)) x := by
    intro x
    have := ((hasDerivAt_neg x).exp).const_sub 2
    have e : -(Real.exp (-x) * -1) = Real.exp (-x) := by ring
    rw [e] at this
    exact this
  have hderiv : deriv (fun x : ℝ => 2 - Real.exp (-x)) = fun x => Real.exp (-x) := by
    funext x; exact (hd x).deriv
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < 2 - Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have key := h (fun x : ℝ => 2 - Real.exp (-x)) 0 le_rfl hpos
    (fun x _ => (hd x).differentiableAt) ?_ ?_ ?_
  · rw [hderiv] at key
    have hO := (key.2 2 two_pos).2
    obtain ⟨C, hC⟩ := hO.bound
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    set x := max N (Real.log (|C| + 1)) with hx
    have h1 := hN x (le_max_left _ _)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
    have hlx : Real.log (|C| + 1) ≤ x := le_max_right _ _
    have hex : |C| + 1 ≤ Real.exp x := by
      calc |C| + 1 = Real.exp (Real.log (|C| + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp x := Real.exp_le_exp.mpr hlx
    have e1 : Real.exp (-x) = Real.exp (-(2 * x)) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1] at h1
    have hp := Real.exp_pos (-(2 * x))
    have : C * Real.exp (-(2 * x)) ≤ |C| * Real.exp (-(2 * x)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hp.le
    nlinarith
  · refine ⟨⟨0, hpos⟩, fun c hc => ?_⟩
    have hb : ∀ y : ℝ, 0 ≤ y → 1 ≤ 2 - Real.exp (-y) ∧ 2 - Real.exp (-y) ≤ 2 := by
      intro y hy
      have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have := Real.exp_pos (-y)
      constructor <;> linarith
    constructor
    · refine Asymptotics.IsBigO.of_bound 2 ?_
      rw [Filter.eventually_atTop]
      refine ⟨0, fun x hx => ?_⟩
      have h1 := hb (c * x) (by positivity)
      have h2 := hb x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · refine Asymptotics.IsBigO.of_bound 2 ?_
      rw [Filter.eventually_atTop]
      refine ⟨0, fun x hx => ?_⟩
      have h1 := hb (c * x) (by positivity)
      have h2 := hb x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  · exact ⟨0, fun x _ => by rw [hderiv]; exact Real.exp_pos _⟩
  · refine ⟨0, Or.inr ?_⟩
    rw [hderiv]
    intro a _ b _ hab
    exact Real.exp_le_exp.mpr (by linarith)
