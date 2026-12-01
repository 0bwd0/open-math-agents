import OMAStatements.S_mo_306460
import Mathlib
open OMA.S_mo_306460 MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_306460.main := by
  intro n m b v hv
  dsimp only
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (OMA.S_mo_306460.residual v i) := by unfold OMA.S_mo_306460.residual; infer_instance
  have H (i : Fin (n+1)) : (law v).real (win m b i) = prob m b v i := by
    classical
    have hwin : MeasurableSet (win m b i) := by
      rw [win, Set.setOf_forall]
      apply MeasurableSet.iInter
      intro j
      apply measurableSet_lt <;> unfold score <;> fun_prop
    unfold Measure.real prob law
    congr 1
    rw [Measure.prod_apply hwin]
    apply lintegral_congr
    intro z
    let A : Set (ℝ × (Fin n → ℝ)) := {p | ∀ j, p.2 j < m i + b i*z+p.1 - (m (i.succAbove j) + b (i.succAbove j)*z)}
    have hA : MeasurableSet A := by
      dsimp only [A]
      rw [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro j
      apply measurableSet_lt <;> fun_prop
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have he := measurePreserving_piFinSuccAbove (fun k => OMA.S_mo_306460.residual v k) i
    have hset : Prod.mk z ⁻¹' win m b i = e ⁻¹' A := by
      ext x
      change (∀ j : Fin n, m _ + b _ * z + x (i.succAbove j) < m i + b i*z + x i) ↔ ∀ j : Fin n, x (i.succAbove j) < m i + b i*z+x i - (m _ + b _*z)
      constructor <;> intro h j <;> specialize h j <;> linarith
    rw [hset, he.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA]
    apply lintegral_congr
    intro t
    have hrect : Prod.mk t ⁻¹' A = univ.pi (fun j : Fin n => Iio (m i+b i*z+t-(m (i.succAbove j)+b (i.succAbove j)*z))) := by
      ext x
      simp [A, Set.mem_pi]
    rw [hrect, Measure.pi_pi]
  exact ⟨H, congrArg mean (funext H), congrArg varIdx (funext H)⟩
