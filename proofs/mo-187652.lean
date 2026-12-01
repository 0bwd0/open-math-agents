import OMAStatements.S_mo_187652
import Mathlib

open OMA.S_mo_187652 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_187652.main := by
  classical
  constructor
  · intro n m hn hm S hS f hf
    constructor
    · intro h
      refine ⟨f, fun _ => le_rfl, ?_⟩
      intro x hx
      rw [map_sum]
      simp only [map_mul]
      apply ne_of_gt
      apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      obtain ⟨i, hi⟩ := h x hx
      exact ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    · rintro ⟨x, hx, h⟩ ⟨g, hg⟩
      exact hg x hx (by simp [map_sum, h])
  · intro n d hn hd
    let j : Fin n := ⟨0, hn⟩
    let q : P n := X j ^ d
    have hq : q.totalDegree = d := by simp [q]
    have hq' : (1 - q).totalDegree = d := by
      apply le_antisymm
      · simpa [hq] using totalDegree_sub (1 : P n) q
      · simpa [hq] using totalDegree_sub (1 : P n) (1 - q)
    refine ⟨![q, 1-q], fun _ => 1, ?_, fun _ => by simp, ?_⟩
    · intro i
      fin_cases i
      · refine ⟨hq, fun _ => 0, ?_, ?_⟩
        · change (∑ _ : Fin n, ((0 : ℝ) - 1 / 2)^2) = _
          simp; ring
        · simp [q, ne_of_gt hd]
      · refine ⟨hq', fun _ => 1, ?_, ?_⟩
        · change (∑ _ : Fin n, ((1 : ℝ) - 1 / 2)^2) = _
          simp; ring
        · simp [q]
    · intro x hx
      simp [Fin.sum_univ_two]
