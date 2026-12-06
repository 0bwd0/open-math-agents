import OMAStatements.S_mo_85743
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro h
  let p : Seminorm ℂ (ℂ × ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp_apply : ∀ x : ℂ × ℂ, p x = ‖x.1‖ := fun x => rfl
  have hp0 : p ≠ 0 := by
    intro h0
    have := congrArg (fun q : Seminorm ℂ (ℂ × ℂ) => q (1, 0)) h0
    simp [hp_apply] at this
  have hpc : Continuous p := by
    have e : (p : ℂ × ℂ → ℝ) = fun x => ‖x.1‖ := funext hp_apply
    rw [e]
    fun_prop
  have key := h (fun _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)) (fun v => rfl) (fun s t v => rfl)
    (fun v => contDiff_const) (fun _ => 1) contDiff_const (0, 1) p hp0 hpc
    (by simp [hp_apply])
  simp only [one_smul, ContinuousLinearMap.id_apply] at key
  rw [integrable_const_iff] at key
  rcases key with h1 | h1
  · simp at h1
  · exact absurd (measure_lt_top (volume : Measure ℝ) Set.univ) (by simp [Real.volume_univ])
