import OMAStatements.S_mo_303926

open OMA.S_mo_303926 in
theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  refine ⟨?_, ?_, ?_⟩
  · have h := (hcos.const_mul a).add (hsin.const_mul b)
    change HasDerivAt (f a b) (a * (-Real.sin t) + b * Real.cos t) t at h
    simpa only [fp, mul_neg, neg_mul] using h
  · have h := (hsin.const_mul (-a)).add (hcos.const_mul b)
    change HasDerivAt (fp a b) ((-a) * Real.cos t + b * (-Real.sin t)) t at h
    rw [show (-a) * Real.cos t + b * (-Real.sin t) = -f a b t by unfold f; ring] at h
    exact h
  · unfold f fp
    calc
      _ = -(a ^ 2 + b ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
