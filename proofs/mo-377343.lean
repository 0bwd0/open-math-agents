import OMAStatements.S_mo_377343
import Mathlib

-- Proof against a statement another account has sent (pull request 135802); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377343.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  have hxx : ∀ i, x i * x i = x i := by
    intro i
    rcases hx i with h | h <;> rw [h] <;> norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h0 hc => ?_, fun h0 hc => ?_⟩
  · have hz : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hr, h, sub_self]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
      intro i _
      rcases hx i with h' | h' <;> rw [h'] <;> split_ifs with hc <;> linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    refine ⟨fun i hci => ?_, fun i hci => ?_⟩
    · have := hall i (Finset.mem_univ i)
      rw [if_pos hci] at this
      rcases hx i with h' | h'
      · rw [h'] at this
        linarith
      · exact h'
    · have := hall i (Finset.mem_univ i)
      rw [if_neg (by linarith)] at this
      rcases hx i with h' | h'
      · exact h'
      · rw [h'] at this
        linarith
  · have hz : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hr, h, sub_self]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - (if c i < 0 then c i else 0) := by
      intro i _
      rcases hx i with h' | h' <;> rw [h'] <;> split_ifs with hc <;> linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    refine ⟨fun i hci => ?_, fun i hci => ?_⟩
    · have := hall i (Finset.mem_univ i)
      rw [if_pos hci] at this
      rcases hx i with h' | h'
      · rw [h'] at this
        linarith
      · exact h'
    · have := hall i (Finset.mem_univ i)
      rw [if_neg (by linarith)] at this
      rcases hx i with h' | h'
      · exact h'
      · rw [h'] at this
        linarith
  · intro i hci
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * x j := by
      intro j _
      rcases hx j with h' | h' <;> rw [h'] <;> nlinarith [hc j]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by rw [hr, h0])
    have := hall i (Finset.mem_univ i)
    rcases hx i with h' | h'
    · exact h'
    · rw [h'] at this
      linarith
  · intro i hci
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ -(c j * x j) := by
      intro j _
      rcases hx j with h' | h' <;> rw [h'] <;> nlinarith [hc j]
    have hs : ∑ j, -(c j * x j) = 0 := by rw [Finset.sum_neg_distrib, hr, h0, neg_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs
    have := hall i (Finset.mem_univ i)
    rcases hx i with h' | h'
    · exact h'
    · rw [h'] at this
      linarith
