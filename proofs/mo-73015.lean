import OMAStatements.S_mo_73015
import Mathlib
open MeasureTheory Set OMA.S_mo_73015
private lemma pointBound (g : ℝ → ℝ) (m x M : ℝ) (hg : ContDiff ℝ 3 g)
    (hM : ∀ y, |iteratedDeriv 3 g y| ≤ M) :
    |g x - quadratic g m x| ≤ M / 6 * |x-m|^3 := by
  by_cases he : m = x
  · subst x; simp [quadratic]
  have hu := uniqueDiffOn_uIcc he
  have hw (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 3) (y : ℝ) (hy : y ∈ uIcc m x) :=
    iteratedDerivWithin_eq_iteratedDeriv (f := g) (n := k) hu (hg.contDiffAt.of_le hk) hy
  obtain ⟨y,hy,H⟩ := taylor_mean_remainder_lagrange (n := 2) he
    ((hg.of_le (by norm_num)).contDiffOn)
    ((hg.contDiffOn.differentiableOn_iteratedDerivWithin (by norm_num) hu).mono uIoo_subset_uIcc_self)
  have hq : taylorWithinEval g 2 (uIcc m x) m x = quadratic g m x := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hw 0 (by norm_num) m left_mem_uIcc,
      hw 1 (by norm_num) m left_mem_uIcc, hw 2 (by norm_num) m left_mem_uIcc,
      iteratedDeriv_one, quadratic, Nat.factorial, smul_eq_mul]
    ring
  rw [← hq, H, hw 3 (by norm_num) y (uIoo_subset_uIcc_self hy)]
  norm_num [Nat.factorial, abs_div, abs_mul, abs_pow]
  have hb := mul_le_mul_of_nonneg_right (hM y) (show 0 ≤ |x-m|^3 by positivity)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X g M hX hg hM
  dsimp only
  let m := ∫ ω, X ω ∂μ
  intro h3 hq
  have hb := h3.const_mul (M/6)
  have hp : ∀ᵐ ω ∂μ, ‖g (X ω) - quadratic g m (X ω)‖ ≤ M/6 * |X ω-m|^3 :=
    Filter.Eventually.of_forall fun ω => pointBound g m (X ω) M hg hM
  have hr : Integrable (fun ω => g (X ω) - quadratic g m (X ω)) μ :=
    hb.mono' ((hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub hq.aestronglyMeasurable) hp
  have hi : Integrable (fun ω => g (X ω)) μ := by
    have hh := hr.add hq
    change Integrable (fun ω => g (X ω) - quadratic g m (X ω) + quadratic g m (X ω)) μ at hh
    simpa only [sub_add_cancel] using hh
  rw [← integral_sub hi hq, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun ω => g (X ω) - quadratic g m (X ω)) hb hp
