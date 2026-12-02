import OMAStatements.S_mo_185793
import Mathlib

namespace OMA.P185793

open MeasureTheory ProbabilityTheory Filter Topology

abbrev H := lp (fun _ : ℕ => ℝ) 2

noncomputable instance : MeasurableSpace H := borel H
instance : BorelSpace H := ⟨rfl⟩

noncomputable def w (k : ℕ) : ENNReal := ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))

noncomputable def ν : Measure ℕ := Measure.sum (fun k => w k • Measure.dirac k)

theorem lint_ν (g : ℕ → ENNReal) : ∫⁻ k, g k ∂ν = ∑' k, w k * g k := by
  rw [ν, lintegral_sum_measure]
  congr 1
  ext k
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem tsum_half : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 * (1 / 2) ^ k := fun k => by ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

instance : IsProbabilityMeasure ν := by
  constructor
  have h := lint_ν (fun _ => 1)
  rw [lintegral_const] at h
  simp only [mul_one, one_mul] at h
  rw [h]
  simp only [w]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (summable_geometric_two.mul_left (1 / 2) |>.congr (fun k => by ring)), tsum_half]
  simp

noncomputable def F (k : ℕ) : H := lp.single 2 k (k : ℝ)

theorem measF : Measurable F := measurable_from_nat

noncomputable def P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure P := by unfold P; infer_instance

theorem inner_F (u : H) (k : ℕ) : @inner ℝ H _ u (F k) = u k * k := by
  rw [F, lp.inner_single_right]
  simp [mul_comm]

theorem lint_P (g : H → ENNReal) :
    ∫⁻ ω, g (F (ω 0)) ∂P = ∑' k, w k * g (F k) := by
  rw [P, (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).lintegral_comp
    (f := fun k => g (F k)) measurable_from_nat, lint_ν]

theorem meas_g (u : H) : Measurable fun y : H => ENNReal.ofReal (Real.exp (@inner ℝ H _ u y)) := by
  apply ENNReal.measurable_ofReal.comp
  apply Real.measurable_exp.comp
  exact (continuous_const.inner continuous_id).measurable

theorem summable_key : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (3 / 2) ^ k) := by
  have : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (3 / 2) ^ k = 1 / 2 * (3 / 4) ^ k := fun k => by
    rw [pow_succ, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← mul_pow]; norm_num
  simp_rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem tsum_key_lt (C : ℝ) (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : ∀ k, g k ≤ C * (3 / 2) ^ k) :
    ∑' k, w k * ENNReal.ofReal (g k) < ⊤ := by
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g k) :=
    (summable_key.mul_left C).of_nonneg_of_le (fun k => by have := hg0 k; positivity)
      (fun k => by
        have := mul_le_mul_of_nonneg_left (hg k) (by positivity : (0:ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))
        linarith)
  have : ∀ k, w k * ENNReal.ofReal (g k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * g k) :=
    fun k => by rw [w, ENNReal.ofReal_mul (by positivity)]
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hg0 k; positivity) hs]
  exact ENNReal.ofReal_lt_top

theorem nat_le (k : ℕ) : (k : ℝ) ≤ 2 * (3 / 2) ^ k := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) k
  norm_num at this ⊢
  linarith

theorem log_two_lt : Real.log 2 < 7 / 10 := by
  have := Real.log_two_lt_d9
  linarith

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem rate_le (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_mo_185793.rate P (fun ω : ℕ → ℕ => F (ω 0)) (lp.single 2 k (1 / 2 : ℝ)) ≤ ((2 : ℝ) : EReal) := by
  unfold OMA.S_mo_185793.rate
  apply iSup_le
  intro u
  have hin : @inner ℝ H _ u (lp.single 2 k (1 / 2 : ℝ)) = u k * (1 / 2) := by
    rw [lp.inner_single_right]; simp [mul_comm]
  rw [hin]
  unfold OMA.S_mo_185793.cumulant
  beta_reduce
  rw [lint_P (fun y => ENNReal.ofReal (Real.exp (@inner ℝ H _ u y)))]
  set t := u k with ht
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- two lower bounds for the cumulant
  have b0 : ((Real.log (1 / 2) : ℝ) : EReal) ≤
      ENNReal.log (∑' j, w j * ENNReal.ofReal (Real.exp (@inner ℝ H _ u (F j)))) := by
    rw [← ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    apply ENNReal.log_le_log
    refine le_trans ?_ (ENNReal.le_tsum 0)
    rw [inner_F, w]
    simp
  have bk : ((Real.log ((1 / 2 : ℝ) ^ (k + 1) * Real.exp (k * t)) : ℝ) : EReal) ≤
      ENNReal.log (∑' j, w j * ENNReal.ofReal (Real.exp (@inner ℝ H _ u (F j)))) := by
    rw [← ENNReal.log_ofReal_of_pos (by positivity)]
    apply ENNReal.log_le_log
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [inner_F, w, ENNReal.ofReal_mul (by positivity), ← ht, mul_comm t]
  have l2 := log_two_lt
  have l2p := log_two_pos'
  by_cases htt : t ≤ Real.log 2
  · refine le_trans (EReal.sub_le_sub le_rfl b0) ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [one_div, Real.log_inv]
    linarith
  · push Not at htt
    refine le_trans (EReal.sub_le_sub le_rfl bk) ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, one_div,
      Real.log_inv]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left htt.le (by linarith : (0 : ℝ) ≤ k - 1 / 2)]

theorem not_compact :
    ¬ IsCompact {x : H | OMA.S_mo_185793.rate P (fun ω : ℕ → ℕ => F (ω 0)) x ≤ ((2 : ℝ) : EReal)} := by
  intro hK
  set s : ℕ → H := fun n => lp.single 2 (n + 1) (1 / 2 : ℝ) with hs
  have hmem : ∀ n, s n ∈ {x : H | OMA.S_mo_185793.rate P (fun ω : ℕ → ℕ => F (ω 0)) x ≤ ((2 : ℝ) : EReal)} :=
    fun n => rate_le (n + 1) (by omega)
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hsep : ∀ i j : ℕ, i ≠ j → 1 / 2 ≤ dist (s i) (s j) := by
    intro i j hij
    rw [dist_eq_norm]
    refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) (s i - s j) (i + 1))
    rw [hs]
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self]
    rw [lp.single_apply_ne 2 (j + 1) _ (by omega)]
    norm_num
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / 4) (by norm_num)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (by omega)
  have h3 := hsep (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N)).ne
  have h4 := dist_triangle_right (s (φ N)) (s (φ (N + 1))) a
  simp only [Function.comp] at h1 h2
  linarith

end OMA.P185793

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185793.main) := by
  intro h
  have hXm : ∀ n, Measurable (fun ω : ℕ → ℕ => OMA.P185793.F (ω n)) := fun n =>
    OMA.P185793.measF.comp (measurable_pi_apply n)
  have key := h OMA.P185793.H (ℕ → ℕ) OMA.P185793.P (fun n ω => OMA.P185793.F (ω n))
    hXm ?_ ?_ ?_ ?_
  · exact OMA.P185793.not_compact (key.1 2)
  · refine ⟨(StronglyMeasurable.of_discrete (f := OMA.P185793.F)).comp_measurable
      (measurable_pi_apply 0) |>.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [OMA.P185793.lint_P (fun y => ‖y‖ₑ)]
    have : ∀ k, ‖OMA.P185793.F k‖ₑ = ENNReal.ofReal (k : ℝ) := fun k => by
      rw [← ofReal_norm, OMA.P185793.F, lp.norm_single (by norm_num)]
      simp
    simp_rw [this]
    exact OMA.P185793.tsum_key_lt 2 _ (fun k => by positivity) OMA.P185793.nat_le
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => OMA.P185793.ν) (X := fun _ => OMA.P185793.F)
      (fun _ => OMA.P185793.measF)
  · intro n
    refine ⟨(hXm n).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    have e : ∀ m, (fun ω : ℕ → ℕ => OMA.P185793.F (ω m)) =
        OMA.P185793.F ∘ (fun ω : ℕ → ℕ => ω m) := fun m => rfl
    rw [e, e, ← Measure.map_map OMA.P185793.measF (measurable_pi_apply n),
      ← Measure.map_map OMA.P185793.measF (measurable_pi_apply 0), OMA.P185793.P,
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : OMA.P185793.H)
      (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))) ?_
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    show OMA.S_mo_185793.cumulant _ _ u < ⊤
    unfold OMA.S_mo_185793.cumulant
    beta_reduce
    rw [OMA.P185793.lint_P (fun y => ENNReal.ofReal (Real.exp (@inner ℝ _ _ u y)))]
    simp_rw [OMA.P185793.inner_F]
    have hlt := OMA.P185793.tsum_key_lt 1 (fun k => Real.exp (u k * k))
      (fun k => (Real.exp_pos _).le) (fun k => by
        rw [one_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h1 : u k ≤ ‖u‖ := le_trans (le_abs_self _)
          (by simpa using lp.norm_apply_le_norm (by norm_num) u k)
        have hk : (0 : ℝ) ≤ k := by positivity
        nlinarith)
    exact lt_of_le_of_ne le_top (fun he => hlt.ne (ENNReal.log_eq_top_iff.mp he))
