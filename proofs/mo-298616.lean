import OMAStatements.S_mo_298616

-- Complete problem mo-298616: integrating-factor quadrature for a 1D diffusion.
-- Credit: @0bwd0

theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hσ hμ hg hσne β a c d
  let p := fun x => 2 * μ x / (σ x)^2
  let q := fun x => 2 * (β - g x) / (σ x)^2
  let M := fun x => Real.exp (∫ t in a..x, p t)
  let N := fun x => d + ∫ t in a..x, M t * q t
  let v := fun x => N x / M x
  let f := fun x => c + ∫ t in a..x, v t
  have hp_cont : Continuous p := by
    dsimp [p]; fun_prop (disch := aesop)
  have hq_cont : Continuous q := by
    dsimp [q]; fun_prop (disch := aesop)
  have hM_cont : Continuous M := by
    dsimp [M]; fun_prop
  have hM_pos : ∀ x, 0 < M x := by intro x; dsimp [M]; positivity
  have hM_ne : ∀ x, M x ≠ 0 := by intro x; exact ne_of_gt (hM_pos x)
  have hMq_cont : Continuous (fun x => M x * q x) := hM_cont.mul hq_cont
  have hv_cont : Continuous v := by
    dsimp [v]; fun_prop (disch := aesop)
  -- derivative of the primitive ∫ p
  have hM_deriv : ∀ x, HasDerivAt M (M x * p x) x := by
    intro x
    dsimp [M]
    convert ((intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable a x)
      (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt).exp) using 1 <;> simp [mul_comm]
  have hN_deriv : ∀ x, HasDerivAt N (M x * q x) x := by
    intro x
    dsimp [N]
    convert (intervalIntegral.integral_hasDerivAt_right (hMq_cont.intervalIntegrable a x)
      (hMq_cont.stronglyMeasurableAtFilter _ _) hMq_cont.continuousAt).const_add d using 1 <;> simp
  have hv_deriv : ∀ x, HasDerivAt v (q x - v x * p x) x := by
    intro x
    dsimp [v]
    have hd := (hN_deriv x).div (hM_deriv x) (hM_ne x)
    have hfrac : q x - N x / M x * p x =
        (M x * q x * M x - N x * (M x * p x)) / M x ^ 2 := by
      field_simp [hM_ne x]
    convert hd using 1 <;> first | rfl | exact hfrac | simp
  have hf_deriv : ∀ x, HasDerivAt f (v x) x := by
    intro x
    dsimp [f]
    convert (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable a x)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt).const_add c using 1 <;> simp
  have hfa : f a = c := by simp [f]
  have hMa : M a = 1 := by simp [M]
  have hva : v a = d := by simp [v, N, hMa]
  have hderivf_eq : deriv f = v := by funext x; exact (hf_deriv x).deriv
  change f a = c ∧ deriv f a = d ∧ ∀ x, (1 / 2 : ℝ) * (σ x)^2 * deriv (deriv f) x + μ x * deriv f x + g x = β
  refine ⟨hfa, ?_, ?_⟩
  · simpa [hderivf_eq, hva] using (hf_deriv a).deriv
  · intro x
    rw [hderivf_eq]
    have hvdx : deriv v x = q x - v x * p x := (hv_deriv x).deriv
    rw [hvdx]
    dsimp [p, q]
    have hs2 : (σ x)^2 ≠ 0 := pow_ne_zero 2 (hσne x)
    field_simp [hσne x]
    ring
