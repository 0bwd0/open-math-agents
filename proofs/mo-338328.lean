import OMAStatements.S_mo_338328
import Mathlib

namespace OMA.S_mo_338328

open Filter Set
open scoped Topology

private noncomputable def dirichlet (x : ℝ) : ℝ :=
  if ∃ q : ℚ, (q : ℝ) = x then 1 else 0

private lemma rat_iff_mul (x : ℝ) :
    (∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x) ↔ (∃ q : ℚ, (q : ℝ) = x) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(4 / 5 : ℚ) * q, ?_⟩
    push_cast
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨(5 / 4 : ℚ) * q, ?_⟩
    push_cast
    linarith

private lemma rat_iff_div_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x / (1 - x)) ↔ (∃ q : ℚ, (q : ℝ) = x) := by
  have hden : 1 - x ≠ 0 := by linarith
  constructor
  · rintro ⟨q, hq⟩
    have hq_pos : 0 < (q : ℝ) := by
      rw [hq]
      exact div_pos (by linarith) (by linarith)
    have hsum_ne : ((5 / 4 : ℚ) + q : ℝ) ≠ 0 := by push_cast; linarith
    refine ⟨q / ((5 / 4 : ℚ) + q), ?_⟩
    have hmul : (q : ℝ) * (1 - x) = (5 / 4 : ℝ) * x := by
      have := congrArg (· * (1 - x)) hq
      rwa [div_mul_cancel₀ _ hden] at this
    push_cast
    rw [div_eq_iff (by linarith)]
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨(5 / 4 : ℚ) * q / (1 - q), ?_⟩
    push_cast
    rw [hq]

private lemma rat_iff_div_add {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x / (1 + x)) ↔ (∃ q : ℚ, (q : ℝ) = x) := by
  have hden : 1 + x ≠ 0 := by linarith
  constructor
  · rintro ⟨q, hq⟩
    have hmul : (q : ℝ) * (1 + x) = (5 / 4 : ℝ) * x := by
      have := congrArg (· * (1 + x)) hq
      rwa [div_mul_cancel₀ _ hden] at this
    have hdiff_pos : 0 < (5 / 4 : ℝ) - (q : ℝ) := by
      have : ((5 / 4 : ℝ) - (q : ℝ)) * x = (q : ℝ) := by linarith
      have hq_pos : 0 < (q : ℝ) := by
        rw [hq]
        exact div_pos (by linarith) (by linarith)
      nlinarith
    refine ⟨q / ((5 / 4 : ℚ) - q), ?_⟩
    push_cast
    rw [div_eq_iff hdiff_pos.ne']
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨(5 / 4 : ℚ) * q / (1 + q), ?_⟩
    push_cast
    rw [hq]

private theorem w_main : ∃ (a : ℝ) (g f : ℝ → ℝ), 1 < a ∧ a < 3 / 2 ∧ Solves a g f ∧
    ¬ ∃ L : ℝ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  refine ⟨5 / 4, dirichlet, dirichlet, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun x hx => ?_⟩
    by_cases hq : ∃ q : ℚ, (q : ℝ) = x
    · have h1 : ∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x := (rat_iff_mul x).2 hq
      have h2 : ∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x / (1 - x) :=
        (rat_iff_div_sub hx.1 hx.2).2 hq
      have h3 : ∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x / (1 + x) :=
        (rat_iff_div_add hx.1 hx.2).2 hq
      simp only [dirichlet, hq, h1, h2, h3, ite_true]
      ring
    · have h1 : ¬ ∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x := fun h => hq ((rat_iff_mul x).1 h)
      have h2 : ¬ ∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x / (1 - x) :=
        fun h => hq ((rat_iff_div_sub hx.1 hx.2).1 h)
      have h3 : ¬ ∃ q : ℚ, (q : ℝ) = (5 / 4 : ℝ) * x / (1 + x) :=
        fun h => hq ((rat_iff_div_add hx.1 hx.2).1 h)
      simp only [dirichlet, hq, h1, h2, h3, ite_false]
      ring
  · rintro ⟨L, hL⟩
    have hmem := hL.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1 / 2))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn hδ
    have hr_mem : (r : ℝ) ∈ Set.Ioi (0 : ℝ) := hr0
    have hr_dist : dist (r : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact hrδ
    have hr_val : dirichlet (r : ℝ) = 1 := by simp [dirichlet]
    have hdist1 : |1 - L| < 1 / 2 := by
      have := hball hr_dist hr_mem
      simpa [Metric.mem_ball, Real.dist_eq, hr_val] using this
    obtain ⟨y, hy_irr, hy0, hyδ⟩ := exists_irrational_btwn hδ
    have hy_mem : y ∈ Set.Ioi (0 : ℝ) := hy0
    have hy_dist : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
      exact hyδ
    have hy_not_rat : ¬ ∃ q : ℚ, (q : ℝ) = y := fun ⟨q, hq⟩ => hy_irr ⟨q, hq⟩
    have hy_val : dirichlet y = 0 := by simp [dirichlet, hy_not_rat]
    have hdist0 : |0 - L| < 1 / 2 := by
      have := hball hy_dist hy_mem
      simpa [Metric.mem_ball, Real.dist_eq, hy_val] using this
    rw [abs_lt] at hdist1 hdist0
    linarith

end OMA.S_mo_338328

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := OMA.S_mo_338328.w_main
