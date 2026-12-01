import OMAStatements.S_mo_247032
import Mathlib
open MeasureTheory OMA.S_mo_247032
private noncomputable def clip (x : ℝ) := max 0 (min 1 x)
private theorem cc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
private theorem cb (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
private theorem mean_bounds {u : ℝ → ℝ} (hu : Continuous u) (l r a b : ℝ) (h : a < b) (H : ∀ x, l ≤ u x ∧ u x ≤ r) : l ≤ avg u a b ∧ avg u a b ≤ r := by
  have hl := intervalIntegral.integral_mono_on (μ := volume) h.le (continuous_const.intervalIntegrable a b) (hu.intervalIntegrable a b) (fun x _ => (H x).1)
  have hr := intervalIntegral.integral_mono_on (μ := volume) h.le (hu.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) (fun x _ => (H x).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hl hr
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).2 (by linarith), (div_le_iff₀ (sub_pos.mpr h)).2 (by linarith)⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032.main) := by
  intro hyp
  let u := fun x : ℝ => 32 + clip (-x)
  have cu : Continuous u := continuous_const.add (cc.comp continuous_neg)
  have B : BMOBound u 1 := by
    refine ⟨cu.intervalIntegrable, fun a b h => ?_⟩
    have U : ∀ x, 32 ≤ u x ∧ u x ≤ 33 := fun x => by dsimp [u]; constructor <;> linarith [(cb (-x)).1, (cb (-x)).2]
    have A := mean_bounds cu 32 33 a b h U
    have D : ∀ x, 0 ≤ |u x - avg u a b| ∧ |u x - avg u a b| ≤ 1 := fun x => ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(U x).1, A.2], by linarith [(U x).2, A.1]⟩⟩
    exact (mean_bounds ((cu.sub continuous_const).abs) 0 1 a b h D).2
  let v := fun x => u x * clip x
  have V : ∀ x ∈ Set.Icc (0:ℝ) 1, v x = 32*x := by
    intro x hx
    change (32 + max 0 (min 1 (-x))) * max 0 (min 1 x) = _
    rw [max_eq_left (le_trans (min_le_right ..) (neg_nonpos.mpr hx.1)), min_eq_right hx.2, max_eq_right hx.1, add_zero]
  have A : avg v 0 1 = 16 := by
    unfold avg
    rw [intervalIntegral.integral_congr (f := v) (g := fun x => 32*x) (by intro x hx; apply V x; simpa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx), intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have H := (hyp clip u 1 1 cc (fun x => by rw [abs_of_nonneg (cb x).1]; exact (cb x).2) B).2 0 1 (by norm_num)
  change avg (fun x => |v x - avg v 0 1|) 0 1 ≤ 1 * 1 at H
  rw [A] at H
  let g := fun x : ℝ => |v x - 16|
  have cg : Continuous g := ((cu.mul cc).sub continuous_const).abs
  have L := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1/4) (continuous_const.intervalIntegrable 0 (1/4)) (cg.intervalIntegrable 0 (1/4)) (fun x hx => by
    change (8:ℝ) ≤ |v x - 16|
    rw [V x ⟨hx.1, by linarith [hx.2]⟩]
    linarith [hx.2, neg_le_abs (32*x-16)])
  have R := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1/4:ℝ) ≤ 1) (f := g) (fun x _ => abs_nonneg _)
  have S := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (cg.intervalIntegrable 0 (1/4)) (cg.intervalIntegrable (1/4) 1)
  change (∫ x in (0:ℝ)..1, g x) / (1-0) ≤ 1*1 at H
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at L H
  linarith
