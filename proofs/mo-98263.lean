import OMAStatements.S_mo_98263
import Mathlib
open MeasureTheory OMA.S_mo_98263
open scoped Real
private lemma bound (g : ℝ → ℝ) (t : ℝ) : ‖ft g t‖ ≤ ∫ x, |g x| := by
  unfold ft Fourier.fourierIntegral VectorFourier.fourierIntegral
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)
theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf h t
  let g := fun x : ℝ => f (x+h)
  have hg : Integrable g := hf.comp_add_right h
  have ht : ft g t = Real.fourierChar (h*t) • ft f t := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume (fun x => (f x : ℂ)) h) t
  have hn : ‖ft g t‖ = ‖ft f t‖ := by rw [ht]; simp
  have lin (s : ℝ → ℝ) (hs : Integrable s) : Integrable (fun x : ℝ => Real.fourierChar (-(x*t)) • (s x : ℂ)) := by
    apply Integrable.mono' hs.norm
    · fun_prop
    · filter_upwards with x
      simp
  have hp : ft (fun x => f x + g x) t = ft f t + ft g t := by
    unfold ft Fourier.fourierIntegral VectorFourier.fourierIntegral
    simp only [Complex.ofReal_add, smul_add]
    apply integral_add <;> first | exact lin f hf | exact lin g hg
  have hm : ft (fun x => f x - g x) t = ft f t - ft g t := by
    unfold ft Fourier.fourierIntegral VectorFourier.fourierIntegral
    simp only [Complex.ofReal_sub, smul_sub]
    apply integral_sub <;> first | exact lin f hf | exact lin g hg
  have p := bound (fun x => f x + g x) t
  have m := bound (fun x => f x - g x) t
  rw [hp] at p
  rw [hm] at m
  have e := parallelogram_law_with_norm_mul ℝ (ft f t) (ft g t)
  rw [hn] at e
  change 4 * ‖ft f t‖ ^ 2 ≤ (∫ x, |f x + g x|) ^ 2 + (∫ x, |f x - g x|) ^ 2
  nlinarith [(sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans p)).2 p, (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans m)).2 m]
