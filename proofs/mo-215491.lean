import OMAStatements.S_mo_215491

open OMA.S_mo_215491

theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  have pow_interval {a e : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (he : 0 ≤ e) :
      a^e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg ha.1 _, Real.rpow_le_one ha.1 ha.2 he⟩
  have one_sub_interval {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      1-a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h3 (n : ℝ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      A3 n x ∈ Set.Icc (0 : ℝ) 1 ∧ A3 n (A3 n x) = x := by
    have hpow := pow_interval hx hn.le
    have hsub := one_sub_interval hpow
    refine ⟨pow_interval hsub (by positivity),?_⟩
    have hh : (A3 n x)^n = 1-x^n := by
      rw [A3, ← Real.rpow_mul hsub.1, one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
    rw [A3, hh, sub_sub_cancel, ← Real.rpow_mul hx.1, one_div, mul_inv_cancel₀ hn.ne', Real.rpow_one]
  refine ⟨?_, ?_, h3⟩
  · intro p hp hp1 x hx
    have hden (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 1-(1-p)*x := by
      have h : (1-p)*x ≤ 1-p := by nlinarith [hx.2, hp1]
      linarith
    have hrange : A1 p x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hx.2]) (hden x hx).le, ?_⟩
      exact (div_le_iff₀ (hden x hx)).mpr (by nlinarith [hx.1, mul_nonneg hp.le hx.1])
    refine ⟨hrange, ?_⟩
    have hpos := hden x hx
    have hpos' := hden (A1 p x) hrange
    change (1-A1 p x)/(1-(1-p)*A1 p x) = x
    apply (div_eq_iff hpos'.ne').mpr
    change 1 - (1-x)/(1-(1-p)*x) =
      x*(1-(1-p)*((1-x)/(1-(1-p)*x)))
    generalize hd : 1-(1-p)*x = d at hpos ⊢
    field_simp [hpos.ne']
    rw [← hd]
    ring
  · intro n hn x hx
    have he (y : ℝ) : A2 n y = 1 - A3 (1/n) (1-y) := by
      simp [A2,A3, one_div, inv_inv]
    have h := h3 (1/n) (by positivity) (1-x) (one_sub_interval hx)
    refine ⟨by rw [he]; exact one_sub_interval h.1, ?_⟩
    rw [he (A2 n x), he x, sub_sub_cancel, h.2, sub_sub_cancel]
