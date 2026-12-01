import OMAStatements.S_mo_369225
import Mathlib
open OMA.S_mo_369225 MeasureTheory Filter Topology
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_369225.main := by
  intro p hp ⟨T, hT⟩
  let C : ℝ →L[ℝ] Space p := Lp.constL p volume ℝ
  have co (r : ℝ) : ∀ᵐ x ∂(volume : Measure unitInterval), C r x = r := (memLp_const r).coeFn_toLp
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have le (n : ℕ) : d n ≤ 1 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).2; simp
  have weak {a : ℕ → ℝ} {r : ℝ} (ha : Tendsto a atTop (𝓝 r)) : Weak p (fun n => C (a n)) (C r) := by
    intro L
    exact (L.continuous.tendsto _).comp ((C.continuous.tendsto _).comp ha)
  have bound {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 2) : ∃ B : ℝ, ∀ n, ‖C (a n)‖ ≤ B :=
    ⟨‖C‖ * 2, fun n => (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _))⟩
  have plus : Tendsto (fun n => 1 + d n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hd
  have minus : Tendsto (fun n => 1 - d n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hd
  have h₁ := hT (fun n => C (1 + d n)) (fun n => C (1 + d n)) (C 1) (C 1)
    (bound (fun n => abs_le.mpr ⟨by linarith [pos n], by linarith [le n]⟩)) (weak plus) (by
      intro n
      filter_upwards [co (1 + d n)] with x hx
      rw [hx, Real.sign_of_pos (by linarith [pos n]), mul_one]) (weak plus)
  have h₂ := hT (fun n => C (1 - d n)) (fun n => C (-(1 - d n))) (C 1) (C (-1))
    (bound (fun n => abs_le.mpr ⟨by linarith [le n], by linarith [pos n]⟩)) (weak minus) (by
      intro n
      filter_upwards [co (1 - d n), co (-(1 - d n))] with x hx hy
      rw [hx, hy, Real.sign_of_neg (by linarith [pos n]), mul_neg_one]) (weak minus.neg)
  have eq := h₁.trans h₂.symm
  have bad : ∀ᵐ x ∂(volume : Measure unitInterval), (1:ℝ) = -1 := by
    filter_upwards [co 1, co (-1)] with x hx hy
    rw [eq] at hx
    exact hx.symm.trans hy
  obtain ⟨_, impossible⟩ := bad.exists
  norm_num at impossible
