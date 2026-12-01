import OMAStatements.S_mo_182279
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_182279.main := by
  intro V _ _ _ _ T hT u ut f a hu hut hf
  constructor
  · intro h
    obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense V
    have hs : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ s,
        ut t v + a t (u t) v = f t v := (ae_ball_iff hcount).2 (fun v _ => h v)
    filter_upwards [hs] with t ht
    have heq : (fun v => ut t v + a t (u t) v) = (fun v => f t v) :=
      Continuous.ext_on hdense ((ut t).continuous.add (a t (u t)).continuous)
        (f t).continuous (fun v hv => ht v hv)
    exact congrFun heq
  · intro h v
    filter_upwards [h] with t ht using ht v
