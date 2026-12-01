import OMAStatements.S_mo_397019
import Mathlib
open MeasureTheory OMA.S_mo_397019
private theorem splitPhase {n m : ℕ} (p : ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (r : Fin n → Row m) : phase (∑ j, ∑ k, T j k * est p r j k) = ∏ i, kernel (n := n) p T (r i).1 (r i).2 := by
  let a := fun (i : Fin n) (j k : Fin m) => if (r i).1 j && (r i).1 k then (T j k / (n : ℝ)) * (if j = k then p⁻¹ else (p^2)⁻¹) * (r i).2 j * (r i).2 k else 0
  have h (j k : Fin m) : T j k * est p r j k = ∑ i, a i j k := by
    unfold est empirical
    rw [← add_mul]
    simp only [div_eq_mul_inv, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : j = k <;> cases h1 : (r i).1 j <;> cases h2 : (r i).1 k <;> simp [a,y,hj,h1,h2,div_eq_mul_inv] <;> ring
  simp_rw [h]
  conv_lhs => arg 1; arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp [phase, kernel, a, Finset.sum_mul, Complex.exp_sum]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_397019.main := by
  intro n m hn hm p hp hp' b _ hb hf μ _ hmean hmom T
  classical
  let β := Measure.pi (fun _ : Fin m => b)
  let f := fun r : Row m => kernel (n := n) p T r.1 r.2
  have meas : Measurable f := by
    let term := fun (j k : Fin m) (r : Row m) => if r.1 j && r.1 k then T j k / (n : ℝ) * (if j=k then p⁻¹ else (p^2)⁻¹) * r.2 j * r.2 k else 0
    have ht (j k : Fin m) : Measurable (term j k) := by
      apply Measurable.ite
      · exact ((measurable_of_finite (fun s : Mask m => s j && s k)).comp measurable_fst) (MeasurableSet.singleton true)
      · fun_prop
      · exact measurable_const
    change Measurable (fun r => Complex.exp ((↑(∑ j, ∑ k, term j k r) : ℂ) * Complex.I))
    fun_prop
  have bound : ∀ r, ‖f r‖ ≤ 1 := by
    intro r
    simp [f,kernel,phase,Complex.norm_exp]
  have hi : Integrable f (β.prod μ) := Integrable.of_bound meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall bound)
  simp_rw [splitPhase]
  change (∫ r, ∏ i, f (r i) ∂Measure.pi (fun _ : Fin n => β.prod μ)) = _
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [integral_prod f hi, integral_fintype hi.integral_prod_left]
  apply Finset.sum_congr rfl
  intro s _
  have hw : β.real {s} = ∏ j, if s j then p else 1-p := by
    simp only [β, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    cases h : s j <;> first | exact hf | exact hb
  rw [hw, Complex.real_smul]
