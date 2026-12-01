import OMAStatements.S_mo_421899
import Mathlib
open OMA.S_mo_421899

private lemma obstruction (f : ℝ → ℝ) (hn : ∃ x, f x ≠ 0) (hd : ∃ x y, f x ≠ f y) : failsBounds f := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨x,y,hxy⟩ := hd
  have scaled (w t : ℝ) (hw : 0 < w) : radon f w (t*w) = f t / w := by
    simp [radon, hw.ne', abs_of_pos hw]
  constructor
  · rintro ⟨M,H⟩
    let w := |f z| / (|M|+1)
    have hw : 0 < w := div_pos (abs_pos.mpr hz) (by positivity)
    have h := H w hw.ne' (z*w)
    rw [scaled w z hw, abs_div, abs_of_pos hw, div_le_iff₀ hw] at h
    have he : w*(|M|+1) = |f z| := by dsimp [w]; field_simp
    have := le_abs_self M
    nlinarith [mul_le_mul_of_nonneg_right this hw.le]
  · rintro ⟨a,C,ha,hC,H⟩
    let D := |f x - f y|
    let K := C * |x-y| ^ a
    have hD : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let w := min 1 (D/(K+1)) / 2
    have hw : 0 < w := by dsimp [w]; exact div_pos (lt_min (by norm_num) (div_pos hD (by linarith))) (by norm_num)
    have hw1 : w ≤ 1 := by dsimp [w]; linarith [min_le_left (1:ℝ) (D/(K+1))]
    have hwD : w < D/(K+1) := by dsimp [w] at *; linarith [min_le_right (1:ℝ) (D/(K+1))]
    have h := H w hw.ne' (y*w) (x*w)
    rw [scaled w x hw, scaled w y hw, ← sub_div, abs_div, abs_of_pos hw, ← sub_mul, abs_mul, abs_of_pos hw, Real.mul_rpow (abs_nonneg _) hw.le, ← mul_assoc] at h
    change D/w ≤ K * w^a at h
    have hle : D/w ≤ K := h.trans (by simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one hw.le hw1 ha.le) hK)
    have h1 := (div_le_iff₀ hw).mp hle
    have h2 := (lt_div_iff₀ (show 0 < K+1 by linarith)).mp hwD
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  refine ⟨obstruction, ?_⟩
  let f := fun x : ℝ => Real.exp (-x^2)
  refine ⟨f, ?_, ?_, fun x => Real.exp_pos _, obstruction f ⟨0, (Real.exp_pos _).ne'⟩ ?_⟩
  · dsimp [f]; fun_prop
  · simpa [f] using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
  · refine ⟨0,1,?_⟩
    simp [f]
    intro h
    have he : Real.exp (- (1:ℝ)) < 1 := (Real.exp_lt_one_iff).2 (by norm_num)
    linarith
