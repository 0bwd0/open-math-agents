import OMAStatements.S_mo_393297
import Mathlib

open OMA.S_mo_393297 Set
open scoped ContDiff

private noncomputable def pulse (s : ℝ) := Real.smoothTransition s * Real.smoothTransition (2-s)
private lemma pulse_smooth : ContDiff ℝ ∞ pulse :=
  Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma reflect_int (f : ℝ → ℝ) (a : ℝ) : (∫ x in (0:ℝ)..a, f (a-x)) = ∫ x in (0:ℝ)..a, f x := by
  simpa using intervalIntegral.integral_comp_sub_left f a (a := 0) (b := a)

theorem OMA.solution : type_of% @OMA.S_mo_393297.main := by
  let y := fun (t x : ℝ) => pulse (t-x)
  let v := fun (t x : ℝ) => pulse (t-(1-x))
  have hs := pulse_smooth
  refine ⟨y,v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ => pulse (p.1-p.2))
    exact hs.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1-p.2))
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ => pulse (p.1-(1-p.2)))
    exact hs.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1-(1-p.2)))
  · intro t _ x _
    have h := (hs.differentiable (by simp)).differentiableAt (x := t-x) |>.hasDerivAt
    have ht := h.comp t ((hasDerivAt_id t).sub_const x)
    have hx := h.comp x ((hasDerivAt_id x).const_sub t)
    change deriv (pulse ∘ (fun z => id z-x)) t + deriv (pulse ∘ HSub.hSub t) x = 0
    rw [ht.deriv, hx.deriv]; ring
  · intro t _; simp [y,v]
  · intro x hx; dsimp [y,pulse]; rw [Real.smoothTransition.zero_of_nonpos (show 0-x ≤ 0 by linarith [hx.1]), zero_mul]
  · intro M hM
    have hb : bulk v = bulk y := by
      unfold bulk
      congr 1
      congr 1
      funext t
      exact congrArg Real.sqrt (reflect_int (fun x => (y t x)^2) 1)
    have he : traceNorm y = traceNorm v := by
      unfold traceNorm
      apply congrArg Real.sqrt
      rw [← reflect_int (fun t => (v t 1)^2) 3]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [v,y,sub_self,sub_zero,pulse]
      rw [show 2-(3-t) = t-1 by ring, show 2-(t-1) = 3-t by ring, mul_comm]
    have hn : 0 ≤ bulk y := by
      apply Real.sSup_nonneg
      rintro _ ⟨t,_,rfl⟩; exact Real.sqrt_nonneg _
    have hp : 0 < traceNorm v := by
      apply Real.sqrt_pos.mpr
      apply intervalIntegral.integral_pos (by norm_num)
      · change ContinuousOn (fun t : ℝ => pulse (t-(1-1)) ^ 2) _
        have hc := hs.continuous
        fun_prop
      · intro x _; positivity
      · exact ⟨1, by constructor <;> norm_num, by norm_num [v,pulse, Real.smoothTransition.one_of_one_le]⟩
    rw [hb, he]
    nlinarith [mul_pos hM hp]
