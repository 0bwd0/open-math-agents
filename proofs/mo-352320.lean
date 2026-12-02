import OMAStatements.S_mo_352320

open OMA.S_mo_352320 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [fiber]
  · intro s hs
    have hx : (X : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
    have hxs : (X : ℚ[X]) + C s ∈ fiber s := Ideal.subset_span (by simp)
    have hc : C s ∈ fiber s := by simpa using (fiber s).sub_mem hxs hx
    apply (Ideal.eq_top_iff_one _).mpr
    have hm := (fiber s).mul_mem_left (C s⁻¹) hc
    rwa [← C_mul, inv_mul_cancel₀ hs, C_1] at hm
