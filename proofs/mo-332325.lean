import OMAStatements.S_mo_332325
import Mathlib
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_332325.main := by
  intro d hd P hP
  classical
  let X (i : Fin d) (x : Fin d → ℝ) := x i
  let m (i : Fin d) := ∫ x, X i x ∂P
  let M (x : Fin d → ℝ) := Finset.univ.sup' Finset.univ_nonempty x
  have hX (i : Fin d) : MemLp (X i) 2 P := by
    let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have h : MemLp id 2 (P.map L) := by rw [IsGaussian.map_eq_gaussianReal]; exact IsGaussian.memLp_two_id
    exact h.comp_of_map L.continuous.aemeasurable
  have hM : Continuous M := by dsimp [M]; fun_prop
  let Y (x : Fin d → ℝ) := M x - M m
  have hI (i : Fin d) : Integrable (fun x => (X i x - m i)^2) P :=
    ((hX i).sub (memLp_const (m i))).integrable_sq
  have hS : Integrable (fun x => ∑ i, (X i x - m i)^2) P := integrable_finsetSum _ (fun i _ => hI i)
  have bound (x : Fin d → ℝ) : Y x ^ 2 ≤ ∑ i, (X i x - m i)^2 := by
    obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    obtain ⟨b, hb, eb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty m
    have h1 : x b ≤ M x := Finset.le_sup' x (Finset.mem_univ b)
    have h2 : m a ≤ M m := Finset.le_sup' m (Finset.mem_univ a)
    have e1 : M x = x a := ea
    have e2 : M m = m b := eb
    have each (i : Fin d) : (X i x - m i)^2 ≤ ∑ j, (X j x - m j)^2 := Finset.single_le_sum (fun j _ => sq_nonneg (X j x - m j)) (Finset.mem_univ i)
    dsimp [Y]
    by_cases h : M m ≤ M x
    · apply le_trans _ (each a)
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans (by dsimp [X]; linarith) (le_abs_self _)
    · apply le_trans _ (each b)
      apply sq_le_sq.mpr
      rw [abs_of_nonpos (by linarith : M x - M m ≤ 0)]
      exact le_trans (by dsimp [X]; linarith) (neg_le_abs _)
  have hY : Continuous Y := hM.sub continuous_const
  have hYI : Integrable (fun x => Y x ^ 2) P := hS.mono' (hY.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y x))] using bound x))
  change variance M P ≤ _
  calc
    variance M P = variance Y P := by dsimp [Y]; rw [variance_sub_const]; exact hM.aestronglyMeasurable
    _ ≤ ∫ x, Y x ^ 2 ∂P := variance_le_expectation_sq hY.aestronglyMeasurable
    _ ≤ ∫ x, ∑ i, (X i x - m i)^2 ∂P := integral_mono hYI hS bound
    _ = _ := by rw [integral_finsetSum _ (fun i _ => hI i)]; apply Finset.sum_congr rfl; intro i _; exact (variance_eq_integral (hX i).aemeasurable).symm
