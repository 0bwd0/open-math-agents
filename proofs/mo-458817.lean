import OMAStatements.S_mo_458817

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  dsimp only
  have h (t : ℝ) : (∫ _x in Set.Ioo (0:ℝ) 1, if t = 0 then (1:ℝ) else 0) =
      if t = 0 then 1 else 0 := by simp [setIntegral_const,Real.volume_Ioo]
  simp_rw [h]
  constructor
  · simp
  · intro hc
    have hlim : Filter.Tendsto (fun t : ℝ => if t = 0 then (1:ℝ) else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht.ne']
    have hh := tendsto_nhds_unique hlim (hc.continuousWithinAt (s := Set.Ioi 0))
    norm_num at hh
