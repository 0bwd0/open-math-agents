import OMAStatements.S_mo_235223
import Mathlib

open MeasureTheory Metric Set OMA.S_mo_235223

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  let E := EuclideanSpace ℝ (Fin d)
  let U : Set E := ball 0 (1/2)
  let P : Set (Fin n → E) := Set.pi univ (fun _ ↦ U)
  have hvol : volume P = volume U ^ n := by
    simp [P, volume_pi_pi]
  have hP : P ⊆ config n d := by
    intro x hx
    have hn (i : Fin n) : ‖x i‖ < 1/2 := by
      exact mem_ball_zero_iff.1 (hx i (mem_univ i))
    exact ⟨fun i ↦ (hn i).trans (by norm_num),
      fun i j ↦ (norm_sub_le _ _).trans_lt (by linarith [hn i, hn j])⟩
  have hbound := hvol ▸ measure_mono (μ := volume) hP
  refine ⟨hbound, ?_⟩
  have hscale : volume U = (1 / 2 : ENNReal)^d * volume (ball (0 : E) 1) := by
    change volume (ball (0 : E) (1/2)) = _
    rw [Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 1/2)]
    simp only [E, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hscale, mul_pow, ← pow_mul, Nat.mul_comm d n] at hbound
  exact hbound
