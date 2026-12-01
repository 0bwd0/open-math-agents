import OMAStatements.S_mo_375062
import Mathlib

open OMA.S_mo_375062 MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem never (x : ℝ≥0 → ℝ) : hit x = ∞ ↔ ∀ t, 0 < x t := by
  rw [hit, sInf_eq_top]
  constructor
  · intro h t
    by_contra! hn
    exact ENNReal.coe_ne_top (h _ ⟨t, hn, rfl⟩)
  · rintro h _ ⟨t, ht, rfl⟩
    exact False.elim ((not_le_of_gt (h t)) ht)

theorem OMA.solution : type_of% @OMA.S_mo_375062.main := by
  classical
  intro Ω _ μ _ X Y _ _ _ hX hY huni hgap
  let A := fun n => {ω | hit (Y n ω) = ∞}
  let B := {ω | hit (X ω) = ∞}
  have hev : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (ω ∈ A n ↔ ω ∈ B) := by
    filter_upwards [huni,hgap] with ω hu hg
    rw [Metric.tendstoUniformly_iff] at hu
    change ∀ᶠ n in atTop, hit (Y n ω) = ∞ ↔ hit (X ω) = ∞
    simp only [never]
    rcases hg with ⟨t, ht⟩ | ⟨ε, he, hh⟩
    · filter_upwards [hu (-X ω t) (by linarith)] with n hn
      have hd := hn t
      rw [Real.dist_eq, abs_lt] at hd
      constructor <;> intro hp
      · have := hp t
        linarith [hd.1]
      · exact False.elim ((not_lt_of_ge ht.le) (hp t))
    · filter_upwards [hu ε he] with n hn
      constructor
      · exact fun _ t => lt_of_lt_of_le he (hh t)
      · intro _ t
        have hd := hn t
        rw [Real.dist_eq, abs_lt] at hd
        linarith [hd.2, hh t]
  let F := fun n => (A n).indicator (1 : Ω → ℝ≥0∞)
  have hm : ∀ n, Measurable (F n) := fun n => measurable_const.indicator (hY n)
  have hb : ∀ n, F n ≤ᵐ[μ] (fun _ => 1) := by
    intro n
    filter_upwards [] with ω
    by_cases h : ω ∈ A n <;> simp [F,h]
  have hc : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (B.indicator (1 : Ω → ℝ≥0∞) ω)) := by
    filter_upwards [hev] with ω h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn
    by_cases hh : ω ∈ B
    · simp [F, hh, hn.mpr hh]
    · simp [F, hh, mt hn.mp hh]
  have hl := tendsto_lintegral_of_dominated_convergence _ hm hb (by simp) hc
  simpa only [F, lintegral_indicator_one (hY _), lintegral_indicator_one hX, A, B] using hl
