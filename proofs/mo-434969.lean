import OMAStatements.S_mo_434969

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_434969.main := by
  intro X Y _ _ _ _ _ _ _ _ μ _ ν _ π _ _ _ κ _ hκ c ψ φ hc hψ _ htop S hσ hfull hS
  let f (p : Y × X) : ℝ := (ψ p.2).toReal + (c p.swap : ℝ)
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  constructor
  · have h := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    exact continuous_coe_real_ereal.measurable.comp h.measurable
  · have hSm : MeasurableSet S := by
      obtain ⟨K, hK, rfl⟩ := hσ
      exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
    have hp : ∀ᵐ p ∂π, p ∈ S := (mem_ae_iff_prob_eq_one hSm).2 hfull
    have hs : ∀ᵐ p ∂ν ⊗ₘ κ, p.swap ∈ S := by
      rw [hκ, ae_map_iff measurable_swap.aemeasurable (hSm.preimage measurable_swap)]
      exact hp
    filter_upwards [Measure.ae_ae_of_ae_compProd hs] with y hy
    have he : (fun x => f (y, x)) =ᵐ[κ y] fun _ => (φ y).toReal := by
      filter_upwards [hy] with x hx
      have heq := (hS (x, y) hx).2.2
      dsimp [f] at heq ⊢
      linarith
    have hb : φ y ≠ ⊥ := by
      obtain ⟨x, hx⟩ := hy.exists
      exact (hS (x, y) hx).2.1
    refine ⟨(integrable_const _).congr he.symm, ?_⟩
    change ((∫ x, f (y, x) ∂κ y : ℝ) : EReal) = φ y
    rw [integral_congr_ae he]
    simp [EReal.coe_toReal (htop y) hb]
