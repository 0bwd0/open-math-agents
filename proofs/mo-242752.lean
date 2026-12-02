import OMAStatements.S_mo_242752

open OMA.S_mo_242752

theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  let e : (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm
  let v : ι → EuclideanSpace ℝ P := e ∘ (indicatorVector ∘ A)
  have hv : LinearIndependent ℝ v ↔ LinearIndependent ℝ (indicatorVector ∘ A) :=
    e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)
  have hg : Matrix.gram ℝ v = (intersectionMatrix A).map (Int.castRingHom ℝ) := by
    ext i j
    change inner ℝ (v i) (v j) = _
    rw [PiLp.inner_apply]
    change (∑ p, (if p ∈ A j then (1 : ℝ) else 0) * (if p ∈ A i then 1 else 0)) =
      (((A i ∩ A j).card : ℤ) : ℝ)
    push_cast
    have hf : (A i ∩ A j) = Finset.univ.filter (fun p => p ∈ A i ∧ p ∈ A j) := by
      ext p
      simp
    have hc : ((A i ∩ A j).card : ℝ) = ∑ p ∈ (A i ∩ A j), (1 : ℝ) := by simp
    rw [hc, hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hpi : p ∈ A i <;> by_cases hpj : p ∈ A j <;> simp [hpi, hpj]
  rw [← hv, ← Matrix.det_gram_ne_zero_iff_linearIndependent, hg]
  change ((Int.castRingHom ℝ).mapMatrix (intersectionMatrix A)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero
