import OMAStatements.S_arxiv_2207_01448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_01448.main := by
  intro a ha k hk S hS hcand
  by_contra h
  simp only [not_exists] at h
  have hle : ∀ i ∈ S, a i ≤ k := fun i hi =>
    ha.2.2.2.2.2 i k (hcand i hi) (fun j _ => h j)
  have hc : S.card ≤ (Finset.Icc 1 (k - 1)).card := by
    apply Finset.card_le_card_of_injOn a
    · intro i hi
      have h1 := hle i hi
      have h2 := h i
      have h3 := ha.2.2.2.1 i
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro x _ y _ hxy
      exact ha.2.2.1 hxy
  simp at hc
  omega

