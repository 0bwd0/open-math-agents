import OMAStatements.S_mo_182360

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨hb, ha, hd, hc⟩ := hn
    have hd' : d = 0 := (mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr hk.ne')
    have hc' : c = 0 := (mul_eq_zero.mp hc).resolve_left hk.ne'
    rw [ha, neg_eq_zero.mp hb, hc', hd'] at h
    norm_num at h
  · have rot (x y θ : ℝ) :
        (x * Real.cos θ - y * Real.sin θ)^2 + (x * Real.sin θ + y * Real.cos θ)^2 =
          x^2 + y^2 := by
      calc
        _ = (x^2 + y^2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
    exact fun t => ⟨rot a b t, rot c d (k*t)⟩
