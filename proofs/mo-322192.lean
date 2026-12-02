import OMAStatements.S_mo_322192
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  intro h
  let μ : Measure ℝ := (1/2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)
  have hμ : ∀ S : Set ℝ, μ S = (1/2 : ENNReal) * (S.indicator 1 0 + S.indicator 1 1) := by
    intro S
    simp [μ, Measure.dirac_apply]; ring
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ]; simp; rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel] <;> simp⟩
  have h0 : μ.real {0} = 1/2 := by
    simp [Measure.real, hμ]
  obtain ⟨δ, hδ, -, p, hp⟩ := h ℝ μ {0} (measurableSet_singleton 0) (by rw [h0]; norm_num)
    (by rw [h0]; norm_num)
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → μ.real (OMA.S_mo_322192.blowup {0} ε) = 1/2 := by
    intro ε he he1
    have h0m : (0:ℝ) ∈ OMA.S_mo_322192.blowup {0} ε := by
      simp [OMA.S_mo_322192.blowup, Metric.infDist_singleton]; exact he.le
    have h1m : (1:ℝ) ∉ OMA.S_mo_322192.blowup {0} ε := by
      simp [OMA.S_mo_322192.blowup, Metric.infDist_singleton]; exact he1
    simp [Measure.real, hμ, h0m, h1m]
  have ht : Filter.Tendsto (fun ε : ℝ => ε * p.eval ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun ε : ℝ => ε * p.eval ε) (nhds 0) (nhds (0 * p.eval 0)) :=
      (continuous_id.mul p.continuous).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε * p.eval ε < 1/2 :=
    ht (Iio_mem_nhds (by norm_num))
  have e2 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε < min δ 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ one_pos))
  have e3 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  have := hp ε h3 (le_of_lt (lt_of_lt_of_le h2 (min_le_left _ _)))
  rw [key ε h3 (lt_of_lt_of_le h2 (min_le_right _ _))] at this
  linarith
