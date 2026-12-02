import OMAStatements.S_mo_34741
import Mathlib

open TopologicalSpace Set in
theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  let a : Opens ℝ := ⟨Iio 0, isOpen_Iio⟩
  let b : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  have hab : a ⊓ b = ⊥ := by
    ext x
    simp only [Opens.coe_inf, Opens.coe_bot, mem_inter_iff, mem_empty_iff_false, iff_false]
    intro ⟨h1, h2⟩
    simp only [a, b, Opens.coe_mk, mem_Iio, mem_Ioi] at h1 h2
    linarith
  have h1 := h (Opens ℝ) a b
  rw [hab, compl_bot, top_himp] at h1
  have h0 : (0:ℝ) ∈ ((aᶜ ⊔ bᶜ : Opens ℝ) : Set ℝ) := by rw [h1]; trivial
  rw [Opens.coe_sup] at h0
  rcases h0 with h0 | h0
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (aᶜ).isOpen 0 h0
    have hm : (-(ε/2) : ℝ) ∈ ((a ⊓ aᶜ : Opens ℝ) : Set ℝ) := by
      rw [Opens.coe_inf]
      refine ⟨?_, hb ?_⟩
      · show (-(ε/2) : ℝ) < 0
        linarith
      · rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_lt]; constructor <;> linarith
    rw [inf_compl_self] at hm
    exact hm
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (bᶜ).isOpen 0 h0
    have hm : ((ε/2) : ℝ) ∈ ((b ⊓ bᶜ : Opens ℝ) : Set ℝ) := by
      rw [Opens.coe_inf]
      refine ⟨?_, hb ?_⟩
      · show (0:ℝ) < ε/2
        linarith
      · rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_lt]; constructor <;> linarith
    rw [inf_compl_self] at hm
    exact hm

