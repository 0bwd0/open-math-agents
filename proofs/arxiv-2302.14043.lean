import OMAStatements.S_arxiv_2302_14043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨fun E _ _ g ω γ x xh h => ⟨?_, ?_⟩, ?_⟩
  · intro k xs
    obtain ⟨h1, -⟩ := h k
    have key : ω • g k (xh k) = x k - x (k + 1) := by rw [h1]; abel
    have e : 2 * ω * inner ℝ (g k (xh k)) (xh k - xs) =
        2 * inner ℝ (x k - x (k + 1)) (xh k - xs) := by
      rw [← key, real_inner_smul_left]; ring
    rw [e, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  · intro k
    obtain ⟨h1, h2⟩ := h (k + 1)
    obtain ⟨_, h4⟩ := h k
    rw [h2, h1, h4]
    simp only [smul_sub]
    abel
  · intro L μ δ ω hL hμ hδ hω0 hω
    have h4 : ω * (4 * L) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hω; exact hω
    have hωL : ω * L ≤ 1 / 4 := by linarith
    have hωμ : ω * μ ≤ 1 / 4 := by nlinarith
    have hsq : (ω * L) ^ 2 ≤ 1 / 16 := by
      have : 0 ≤ ω * L := by positivity
      nlinarith
    have hd : 0 ≤ ω ^ 2 * δ := by positivity
    constructor <;> nlinarith
