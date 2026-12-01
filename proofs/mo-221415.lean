import OMAStatements.S_mo_221415
import Mathlib

open OMA.S_mo_221415

theorem OMA.solution : type_of% @OMA.S_mo_221415.main := by
  constructor
  · intro t
    exact continuous_iff_le_induced
  · intro c d
    letI : TopologicalSpace Curve := lengthTopology
    constructor
    · intro h
      have hi : Inseparable c d := h
      exact (hi.map (f := arcLength) continuous_induced_dom).eq
    · intro h
      change @nhds _ (TopologicalSpace.induced arcLength _) c = @nhds _ (TopologicalSpace.induced arcLength _) d
      rw [nhds_induced, nhds_induced, h]
