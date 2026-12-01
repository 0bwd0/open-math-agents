import OMAStatements.S_mo_501459
import Mathlib
open MeasureTheory OMA.S_mo_501459 Filter
open scoped BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  intro A Ω _ _ ν _ _ μ _
  have hm (g : BC) (u : X ν) : MemLp (fun x => g (u x)) 2 ν :=
    MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
      (.of_forall fun x => g.norm_coe_le_norm _)
  let T (g : BC) (u : X ν) := (hm g u).toLp _
  have ht (g : BC) (u : X ν) : ∀ᵐ x ∂ν, T g u x = g (u x) := (hm g u).coeFn_toLp
  refine ⟨T, ht, ?_, ?_⟩
  · intro f hf u
    let e : X ν := Lp.const 2 ν (1 : ℝ)
    have hl : LipschitzWith ‖e‖₊ (fun g => T g u) := by
      apply LipschitzWith.of_dist_le_mul
      intro g h
      simp only [dist_eq_norm, coe_nnnorm]
      rw [mul_comm]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (T g u) (T h u), ht g u, ht h u, Lp.coeFn_const 2 ν (1 : ℝ)] with x hx hg hh he
      change ‖(T g u - T h u) x‖ ≤ ‖g-h‖ * ‖e x‖
      change (T g u - T h u) x = T g u x - T h u x at hx
      change e x = 1 at he
      rw [hx,hg,hh,he,norm_one,mul_one]
      exact (g-h).norm_coe_le_norm _
    exact hl.continuous.comp_aestronglyMeasurable hf
  · let g : BC := BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1 (fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x)
    refine ⟨fun _ => g, aestronglyMeasurable_const, .of_forall (fun ω => ?_), ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      simp only [dist_eq_norm, NNReal.coe_one, one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (T g u) (T g v), ht g u, ht g v, Lp.coeFn_sub u v] with x hx hu hv hy
      change (T g u - T g v) x = T g u x - T g v x at hx
      change (u-v) x = u x - v x at hy
      rw [hx,hu,hv,hy]
      change |Real.sin (u x) - Real.sin (v x)| ≤ _
      simpa [dist_eq_norm] using Real.lipschitzWith_sin.dist_le_mul (u x) (v x)
    · rintro ⟨a,b,h⟩
      obtain ⟨ω,hω⟩ := h.exists
      have hall (r : ℝ) : Real.sin r = a ω + b ω * r := by
        let u : X ν := Lp.const 2 ν r
        obtain ⟨x,h1,h2,h3⟩ := ((hω u).and ((ht g u).and (Lp.coeFn_const 2 ν r))).exists
        change u x = r at h3
        rw [h2,h3] at h1
        exact h1
      have h0 := hall 0
      have hp := hall Real.pi
      have hh := hall (Real.pi/2)
      rw [Real.sin_zero] at h0
      rw [Real.sin_pi] at hp
      rw [Real.sin_pi_div_two] at hh
      linarith
