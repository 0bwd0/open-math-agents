import OMAStatements.S_mo_140950
import Mathlib
open MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro T _ V _ _ _ u du f A μ _ _
  constructor
  · intro h
    haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    let d := denseSeq V
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, du t (d n) + A (u t) (d n) = f t (d n) :=
      ae_all_iff.2 (fun n => h (fun _ => d n) (memLp_const (d n)))
    filter_upwards [hall] with t ht
    ext w
    change du t w + A (u t) w = f t w
    exact (denseRange_denseSeq V).induction_on w (isClosed_eq ((du t).continuous.add (A (u t)).continuous) (f t).continuous) ht
  · intro h v _
    filter_upwards [h] with t ht
    exact DFunLike.congr_fun ht (v t)
