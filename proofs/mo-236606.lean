import OMAStatements.S_mo_236606
import Mathlib

open Matrix OMA.S_mo_236606

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro n A _ d d₁ d₂ R _ _ hd _ hr hg μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  have he : |μ - (A i i + d i)| ≤ radius A i := by
    convert hi using 1
    · simp
    · unfold radius
      apply Finset.sum_congr rfl
      intro j hj
      simp [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm]
  refine ⟨i, he, ?_⟩
  obtain ⟨hL, hU⟩ := abs_le.mp he
  rcases hd i with h | h
  · exact Or.inl ⟨h, by linarith [hr i, le_abs_self (A i i)]⟩
  · exact Or.inr ⟨h, by linarith [hr i, neg_le_abs (A i i)]⟩
