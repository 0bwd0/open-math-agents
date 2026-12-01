import OMAStatements.S_mo_245214
import Mathlib
open MeasureTheory Filter
open scoped ENNReal
private noncomputable def p : Measure Bool := (2:ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
private instance : IsProbabilityMeasure p := ⟨by simp [p]; rw [← mul_two]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private def v (k : ℕ) (b : Bool) := 2*k + (if b then 3 else 2)
private theorem evenIt (k : ℕ) (b : Bool) : Bool.not^[2*k] b = b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply]; simpa using ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro h
  have hm : Measurable Bool.not := Measurable.of_discrete
  have hp : MeasurePreserving Bool.not p p := by
    constructor
    · exact hm
    · simp [p, Measure.map_smul, Measure.map_add, hm, add_comm]
  have he : ∀ s : Set Bool, MeasurableSet s → Bool.not ⁻¹' s = s → p s = 0 ∨ p sᶜ = 0 := by
    intro s _ hs
    have e := Set.ext_iff.mp hs false
    change (true ∈ s ↔ false ∈ s) at e
    by_cases hf : false ∈ s
    · right
      have ht := e.mpr hf
      have : s = Set.univ := Set.eq_univ_of_forall (by intro b; cases b <;> assumption)
      rw [this, Set.compl_univ, measure_empty]
    · left
      have ht := mt e.mp hf
      have : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by intro b; cases b <;> assumption)
      rw [this, measure_empty]
  specialize h Bool Bool p Bool.not hp he id measurable_id v (fun _ => Measurable.of_discrete) (by intro b; cases b <;> constructor <;> simp [v, StrictMono]) (by
    intro k n
    by_cases hn : 2 ≤ n
    · let i : Fin (n-1) := ⟨0, by omega⟩
      have hm' : Measurable (v k) := Measurable.of_discrete
      exact ⟨{f | v k (f i) = n}, (hm'.comp (measurable_pi_apply i)) (measurableSet_singleton n), fun w => by simp [i]⟩
    · exact ⟨∅, MeasurableSet.empty, fun b => by cases b <;> simp [v] <;> omega⟩) {true} (measurableSet_singleton _) (by simp [p])
  have z (k : ℕ) : {w | Bool.not^[v k w] w ∈ ({true} : Set Bool)} = ∅ := by
    ext b; cases b <;> simp [v, Function.iterate_add_apply, evenIt]
  simpa only [z, measure_empty, limsup_const, lt_self_iff_false] using h
