import OMAStatements.S_arxiv_2502_16673
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hψ hlim hγ ζ
  have hlo : ∀ᶠ η in 𝓝[≠] (0:ℝ), ψ (γ (ζ - 1)) η < ζ :=
    (hlim (ζ - 1)).eventually (Iio_mem_nhds (by linarith))
  have hhi : ∀ᶠ η in 𝓝[≠] (0:ℝ), ζ < ψ (γ (ζ + 1)) η :=
    (hlim (ζ + 1)).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hlo.and hhi))
  have hab : γ (ζ - 1) ≤ γ (ζ + 1) := hγ (by linarith)
  let ηs : ℕ → ℝ := fun t => δ / ((t : ℝ) + 2)
  have hηpos : ∀ t, 0 < ηs t := fun t => by positivity
  have hηlt : ∀ t, ηs t < δ := fun t => by
    show δ / ((t : ℝ) + 2) < δ
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hex : ∀ t, ∃ x ∈ Set.Icc (γ (ζ - 1)) (γ (ζ + 1)), ψ x (ηs t) = ζ := by
    intro t
    have hP' := hP (by rw [Real.dist_eq, sub_zero, abs_of_pos (hηpos t)]; exact hηlt t)
      (show ηs t ∈ ({0}ᶜ : Set ℝ) from (hηpos t).ne')
    have hcont : ContinuousOn (fun x => ψ x (ηs t)) (Set.Icc (γ (ζ - 1)) (γ (ζ + 1))) := by
      have : ContinuousOn (Function.uncurry ψ ∘ fun x => (x, ηs t))
          (Set.Icc (γ (ζ - 1)) (γ (ζ + 1))) :=
        hψ.comp (Continuous.continuousOn (by fun_prop))
          (fun x _ => ⟨Set.mem_univ _, (hηpos t).ne'⟩)
      exact this
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hab hcont ⟨hP'.1.le, hP'.2.le⟩
    exact ⟨x, hx, hxe⟩
  choose γs hγs hγe using hex
  refine ⟨γs, ηs, ⟨max |γ (ζ - 1)| |γ (ζ + 1)|, fun t => ?_⟩, fun t => (hηpos t).ne', ?_, hγe⟩
  · have := hγs t
    exact abs_le.2 ⟨by linarith [this.1, neg_abs_le (γ (ζ - 1)), le_max_left |γ (ζ - 1)| |γ (ζ + 1)|],
      by linarith [this.2, le_abs_self (γ (ζ + 1)), le_max_right |γ (ζ - 1)| |γ (ζ + 1)|]⟩
  · have := (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
    refine this.congr (fun t => ?_)
    simp only [Function.comp, ηs]
    push_cast
    ring
