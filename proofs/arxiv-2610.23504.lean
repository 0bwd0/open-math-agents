import OMAStatements.S_arxiv_2610_23504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23504.main := by
  intro N β α hβ hsum hα0 hα1
  constructor
  · rintro ⟨q, hq, hT⟩
    have hprob : 0 < α ^ (Finset.univ : Finset (Fin N)).card *
        (1 - α) ^ (N - (Finset.univ : Finset (Fin N)).card) := by
      have : 0 < 1 - α := by linarith
      positivity
    have hpos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin N)), β i := by
      rw [hsum]; norm_num
    have h := hT Finset.univ hprob hpos
    rw [hsum, abs_of_pos (by linarith : 0 < 1 - α)] at h
    have hlt : (1 - α) / α < 1 := lt_of_le_of_lt h hq
    rw [div_lt_one hα0] at hlt
    linarith
  · intro hhalf
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : ∑ i ∈ (Finset.univ : Finset (Fin N)), β i = 0 := by rw [h]; simp
      linarith
    set m : ℝ := Finset.univ.inf' huniv β
    have hm_pos : 0 < m := (Finset.lt_inf'_iff huniv).mpr (fun i _ => hβ i)
    have hm_le : ∀ i, m ≤ β i := fun i => Finset.inf'_le β (Finset.mem_univ i)
    refine ⟨max ((1 - α) / α) (1 - m / α), ?_, ?_⟩
    · rw [max_lt_iff]
      refine ⟨by rw [div_lt_one hα0]; linarith, ?_⟩
      have : 0 < m / α := div_pos hm_pos hα0
      linarith
    · intro T _ hS
      have hTne : T.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hS
      obtain ⟨i₀, hi₀⟩ := hTne
      have hlow : m ≤ ∑ i ∈ T, β i :=
        le_trans (hm_le i₀) (Finset.single_le_sum (fun i _ => (hβ i).le) hi₀)
      have hhigh : ∑ i ∈ T, β i ≤ 1 := by
        calc ∑ i ∈ T, β i ≤ ∑ i ∈ Finset.univ, β i :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => (hβ i).le)
          _ = 1 := hsum
      rw [div_le_iff₀ hα0, abs_le]
      have hq1 : (1 - α) / α ≤ max ((1 - α) / α) (1 - m / α) := le_max_left _ _
      have hq2 : 1 - m / α ≤ max ((1 - α) / α) (1 - m / α) := le_max_right _ _
      have hq1' : 1 - α ≤ max ((1 - α) / α) (1 - m / α) * α := by
        have := (div_le_iff₀ hα0).mp hq1; linarith
      have hq2' : α - m ≤ max ((1 - α) / α) (1 - m / α) * α := by
        have hmul := mul_le_mul_of_nonneg_right hq2 hα0.le
        have : (1 - m / α) * α = α - m := by field_simp
        linarith
      constructor <;> linarith
