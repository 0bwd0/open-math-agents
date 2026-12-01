import OMAStatements.S_mo_249832
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_249832.main := by
  intro Ω S _ _ P _ ν Θ f θ X T _ hX _ _ hT _ hbd
  obtain ⟨B,hB⟩ := hbd
  intro est hc
  have hm (n : ℕ) : Measurable (est n) := measurable_subtype_coe.comp ((hT n).comp (measurable_pi_lambda _ fun j => hX j))
  have hb (n : ℕ) (ω : Ω) : |est n ω| ≤ B := hB _
  constructor
  · intro n k
    apply (integrable_const (μ := P) (B^k)).mono'
    · exact ((hm n).abs.pow_const k).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb n ω) _
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    have hc' : TendstoInMeasure P (fun i => est (ns i)) atTop (fun _ => (θ : ℝ)) := hc.comp hns
    obtain ⟨ms, _, hms⟩ := hc'.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hd := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun i ω => |est (ns (ms i)) ω - θ|) (f := fun _ => (0 : ℝ))
      (fun _ => B + |(θ : ℝ)|) (fun i => ((hm _).sub measurable_const).abs.aestronglyMeasurable)
      (integrable_const _) (fun i => by
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hb _ _) le_rfl)) (by
        filter_upwards [hms] with ω hω
        simpa using (hω.sub (tendsto_const_nhds (x := (θ : ℝ)))).abs)
    simpa using hd
