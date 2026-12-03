import OMAStatements.S_mo_209974

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have hnorm : ‖(2 / 3 : ℂ)‖ < 1 := by norm_num
    have hs := hasSum_geometric_of_norm_lt_one hnorm
    have hval : (1 - (2 / 3 : ℂ))⁻¹ = 3 := by norm_num
    rw [hval] at hs
    simpa only [pow_zero, mul_one] using hs
  · intro z hz
    exact hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hz.symm)
  · intro hsum
    have hrow : ∀ k : ℕ, OMA.S_mo_209974.row k (1 / 2 : ℂ) = 1 := by
      intro k
      unfold OMA.S_mo_209974.row
      have hbin : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (1 / 2 : ℂ) ^ j =
          (3 / 2 : ℂ) ^ k := by
        have h := add_pow (1 / 2 : ℂ) (1 : ℂ) k
        have h1 : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
        rw [h1] at h
        rw [h]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hbin, ← mul_pow]
      norm_num
    have h0 : Tendsto (fun k : ℕ => OMA.S_mo_209974.row k (1 / 2 : ℂ)) atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    have h1 : Tendsto (fun k : ℕ => OMA.S_mo_209974.row k (1 / 2 : ℂ)) atTop (nhds 1) := by
      simpa only [hrow] using tendsto_const_nhds
    have heq : (0 : ℂ) = 1 := tendsto_nhds_unique h0 h1
    norm_num at heq
