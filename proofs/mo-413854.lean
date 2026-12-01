import OMAStatements.S_mo_413854
import Mathlib
open MeasureTheory Set Filter Topology
open scoped ContDiff

private noncomputable def t (N r : ℝ) := 2 + Real.log r / N
private lemma dt {N r : ℝ} (hr : 0 < r) : HasDerivAt (t N) (r⁻¹ / N) r :=
  ((Real.hasDerivAt_log hr.ne').div_const N).const_add 2

private lemma energy (ψ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) (N : ℝ) (hN : 0 < N)
    (h0 : ∀ x ≤ 0, ψ x = 0) (h1 : ∀ x ≥ 1, ψ x = 1) :
    (∫ r in Ioi (0 : ℝ), deriv (ψ ∘ t N) r ^ 2 * r) = (∫ x in (0:ℝ)..1, deriv ψ x ^ 2) / N := by
  let a := Real.exp (-2*N)
  let b := Real.exp (-N)
  have ha : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have ta : t N a = 0 := by simp [t,a]; field_simp; ring
  have tb : t N b = 1 := by norm_num [t,b,hN.ne']
  have mono : StrictMonoOn (t N) (Ioi 0) := by
    intro x hx y hy hxy
    exact add_lt_add_right (div_lt_div_of_pos_right (Real.strictMonoOn_log hx hy hxy) hN) _
  let F := fun r => deriv (ψ ∘ t N) r ^ 2 * r
  have restrict : (∫ r in Ioi (0:ℝ), F r) = ∫ r in Icc a b, F r := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun x hx => ha.trans_le hx.1
    · intro x hx
      rcases hx with ⟨hx, ho⟩
      have hx' : 0 < x := hx
      have : deriv (ψ ∘ t N) x = 0 := by
        by_cases h : x < a
        · have he : ψ ∘ t N =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Ioo_mem_nhds hx' h] with y hy
            exact h0 _ ((mono hy.1 ha hy.2).le.trans ta.le)
          simpa using he.deriv_eq
        · have h' : b < x := lt_of_not_ge (fun hh => ho ⟨le_of_not_gt h, hh⟩)
          have he : ψ ∘ t N =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h'] with y hy
            exact h1 _ (tb.ge.trans (mono (ha.trans_le hab) ((ha.trans_le hab).trans hy) hy).le)
          simpa using he.deriv_eq
      simp [F,this]
  change (∫ r in Ioi (0:ℝ), F r) = _
  rw [restrict, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let g := fun x => deriv ψ x ^ 2 / N
  have hc : Continuous g := ((hs.continuous_deriv (by norm_num)).pow 2).div_const N
  have eq := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (g := g) (f := t N) (f' := fun r => r⁻¹ / N)
    (fun x hx => dt (ha.trans_le ((uIcc_of_le hab ▸ hx).1))) (by
      apply ContinuousOn.div_const
      apply continuousOn_id.inv₀
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact (ha.trans_le hx.1).ne') hc
  rw [ta,tb] at eq
  calc
    _ = ∫ r in a..b, (g ∘ t N) r * (r⁻¹ / N) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab] at hr
      have hp := ha.trans_le hr.1
      have hd := ((hs.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp r (dt (N:=N) hp)).deriv
      change deriv (ψ ∘ t N) r ^ 2 * r = (deriv ψ (t N r)^2 / N) * (r⁻¹ / N)
      rw [hd]
      field_simp <;> ring
    _ = _ := by rw [eq]; simp [g,intervalIntegral.integral_div]

theorem OMA.solution : type_of% @OMA.S_mo_413854.main := by
  intro ψ hs hr h0 h1
  let N := fun n : ℕ => (n:ℝ)+1
  have hp (n) : 0 < N n := by dsimp [N]; positivity
  have ht : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨fun n => ψ ∘ t (N n), fun n => Real.exp (-2*N n), fun n => Real.exp (-N n), ?_, Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht), ?_, ?_⟩
  · intro n
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by linarith [hp n]), Real.exp_le_one_iff.mpr (by linarith [hp n])⟩
  · intro n
    refine ⟨hs.comp_contDiffOn ?_, fun r _ => hr _, ?_, ?_⟩
    · exact contDiffOn_const.add (((contDiffOn_id.log (fun x hx => ne_of_gt hx))).div_const _)
    · intro r h
      apply h0
      have hh := Real.log_le_log h.1 h.2
      rw [Real.log_exp] at hh
      dsimp [t]; linarith [(div_le_iff₀ (hp n)).mpr (show Real.log r ≤ -2 * N n from hh)]
    · intro r h
      apply h1
      have hh := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at hh
      dsimp [t]; linarith [(le_div_iff₀ (hp n)).mpr (show (-1:ℝ)*N n ≤ Real.log r by linarith)]
  · simp_rw [energy ψ hs _ (hp _) h0 h1]
    exact tendsto_const_nhds.div_atTop ht
