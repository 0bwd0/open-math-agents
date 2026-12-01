import OMAStatements.S_mo_345362
import Mathlib
open MeasureTheory Set OMA.S_mo_345362

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd
  letI := borel (Maps d)
  letI : BorelSpace (Maps d) := ⟨rfl⟩
  let k : unitInterval → Maps d := fun t => ContinuousMap.const (E d) (fun _ => (t : ℝ))
  have hc : Continuous k := by unfold k; fun_prop
  have hi : Function.Injective k := by
    intro x y h
    exact Subtype.ext (congrArg (fun f : Maps d => f 0 ⟨0, hd⟩) h)
  refine ⟨volume.map k, Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ⟨?_⟩, ?_⟩
  · intro f
    rw [Measure.map_apply hc.measurable (measurableSet_singleton f)]
    exact (Set.subsingleton_singleton.preimage hi).measure_zero _
  · intro g
    have hh : Continuous (fun f : Maps d => f.comp g) := by fun_prop
    refine ⟨hh.measurable, ?_⟩
    rw [Measure.map_map hh.measurable hc.measurable]
    rfl
