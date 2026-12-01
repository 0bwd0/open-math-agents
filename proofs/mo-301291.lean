import OMAStatements.S_mo_301291

open OMA.S_mo_301291

theorem OMA.solution : type_of% @OMA.S_mo_301291.main := by
  intro H_all
  let I : Ideal (MvPolynomial (Fin 3) ℂ) := ⊥
  have hI_prime : I.IsPrime := Ideal.isPrime_bot
  have hI_smooth : Algebra.Smooth ℂ ((MvPolynomial (Fin 3) ℂ) ⧸ I) := by
    have : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ) := {}
    let e : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] (MvPolynomial (Fin 3) ℂ) ⧸ I :=
      AlgEquiv.ofBijective (Ideal.Quotient.mkₐ ℂ I)
        ⟨fun x y h => sub_eq_zero.mp (by simpa [I, Ideal.Quotient.eq] using h),
          Ideal.Quotient.mk_surjective⟩
    exact Algebra.Smooth.of_equiv e
  let X : Set (Fin 3 → ℂ) := {z | ∀ p ∈ I, MvPolynomial.eval z p = 0}
  have hX : X = Set.univ := by
    ext z
    simp [X, I]
  let fL : (Fin 3 → ℂ) →ₗ[ℝ] (Fin (2 * 3) → ℝ) :=
    { toFun := fun z i => if hi : i.1 < 3 then (z ⟨i.1, hi⟩).re else (z ⟨i.1 - 3, by omega⟩).im
      map_add' := fun x y => by ext i; by_cases hi : i.1 < 3 <;> simp [hi]
      map_smul' := fun c x => by ext i; by_cases hi : i.1 < 3 <;> simp [hi] }
  let gL : (Fin (2 * 3) → ℝ) →ₗ[ℝ] (Fin 3 → ℂ) :=
    { toFun := fun w j => ⟨w ⟨j.1, by omega⟩, w ⟨j.1 + 3, by omega⟩⟩
      map_add' := fun x y => by funext j; apply Complex.ext <;> simp
      map_smul' := fun c x => by funext j; apply Complex.ext <;> simp }
  have hgf : ∀ z, gL (fL z) = z := by
    intro z
    funext j
    simp only [gL, fL, LinearMap.coe_mk, AddHom.coe_mk]
    have hj : j.1 < 3 := j.2
    simp [hj]
  have hfg : ∀ w, fL (gL w) = w := by
    intro w
    ext i
    simp only [fL, gL, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · exact congr_arg w (Fin.ext rfl)
    · exact congr_arg w (Fin.ext (by dsimp only; omega))
  have hf_diffeo : ∃ f : (Fin 3 → ℂ) → (Fin (2 * 3) → ℝ), diffeoOn ℝ X Set.univ f := by
    refine ⟨fL, gL, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z _
      trivial
    · intro w _
      rw [hX]
      trivial
    · intro z _
      exact hgf z
    · intro w _
      exact hfg w
    · intro k
      exact (fL.toContinuousLinearMap.contDiff.of_le le_top).contDiffOn
    · intro k
      exact (gL.toContinuousLinearMap.contDiff.of_le le_top).contDiffOn
  let U : Set (Fin 3 → ℂ) := {z | z 0 ≠ 0}
  have hUX : U ⊆ X := by
    rw [hX]
    exact Set.subset_univ _
  have hU_open : IsOpen ((fun x : X => x.val) ⁻¹' U) :=
    (isOpen_ne.preimage (continuous_apply 0)).preimage continuous_subtype_val
  have hU_dense : X ⊆ closure U := by
    intro z _
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℂ := if z 0 = 0 then (ε / 2 : ℝ) else 0
    let z' : Fin 3 → ℂ := fun i => if i = 0 then z 0 + δ else z i
    refine ⟨z', ?_, ?_⟩
    · simp only [U, Set.mem_ofPred_eq, z', ↓reduceIte, δ]
      split_ifs with hz0
      · rw [hz0, zero_add]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      · rw [add_zero]
        exact hz0
    · rw [dist_pi_lt_iff hε]
      intro i
      dsimp [z']
      split_ifs with hi
      · subst hi
        rw [dist_self_add_right]
        dsimp [δ]
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        · simpa using hε
      · simpa using hε
  let h : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z i => if i = 0 then (z 0)⁻¹ else z i
  have h_cd : ∀ k : ℕ, ContDiffOn ℂ k h U := by
    intro k
    rw [contDiffOn_pi]
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [h, ↓reduceIte]
      exact (contDiff_apply ℂ ℂ 0).contDiffOn.inv (fun z hz => hz)
    · simp only [h, hi, ↓reduceIte]
      exact (contDiff_apply ℂ ℂ i).contDiffOn
  have hh_diffeo : diffeoOn ℂ U U h := by
    refine ⟨h, ?_, ?_, ?_, ?_, h_cd, h_cd⟩
    · intro z hz
      simpa [h, U] using hz
    · intro z hz
      simpa [h, U] using hz
    · intro z _
      ext i
      dsimp [h]
      split_ifs with hi
      · subst hi
        simp
      · rfl
    · intro z _
      ext i
      dsimp [h]
      split_ifs with hi
      · subst hi
        simp
      · rfl
  obtain ⟨H, hH_diffeo, hH_eq⟩ :=
    H_all 3 3 3 I I (by decide) hI_prime hI_prime hI_smooth hI_smooth hf_diffeo hf_diffeo
      U U h hUX hUX hU_open hU_open hU_dense hU_dense hh_diffeo
  obtain ⟨_, _, _, _, _, hH_cd, _⟩ := hH_diffeo
  have hH_cont : Continuous H := by
    have h0 : ContDiffOn ℂ 0 H Set.univ := by
      have := hH_cd 0
      change ContDiffOn ℂ 0 H X at this
      rwa [hX] at this
    rw [contDiffOn_univ] at h0
    exact h0.continuous
  let γ : ℕ → (Fin 3 → ℂ) := fun m i => if i = 0 then (((m : ℂ) + 1)⁻¹) else 0
  have hγ_mem : ∀ m, γ m ∈ U := by
    intro m
    simp only [U, Set.mem_ofPred_eq, γ, ↓reduceIte, ne_eq, inv_eq_zero]
    exact_mod_cast Nat.succ_ne_zero m
  have hγ_tendsto : Filter.Tendsto γ Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    dsimp [γ]
    split_ifs
    · have hreal : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hc : Filter.Tendsto (fun m : ℕ => (((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ))) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
      refine hc.congr fun m => ?_
      push_cast
      rfl
    · exact tendsto_const_nhds
  have hH_tendsto : Filter.Tendsto (fun m => ‖(H (γ m)) 0‖) Filter.atTop (nhds ‖(H 0) 0‖) := by
    have h1 := ((continuous_apply 0).comp hH_cont).continuousAt.tendsto.comp hγ_tendsto
    exact h1.norm
  have h_eq_norm : ∀ m : ℕ, ‖(H (γ m)) 0‖ = (m : ℝ) + 1 := by
    intro m
    rw [hH_eq (hγ_mem m)]
    simp only [h, γ, ↓reduceIte, inv_inv]
    have hcast : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h_bdd : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop (nhds ‖(H 0) 0‖) :=
    hH_tendsto.congr h_eq_norm
  rw [Metric.tendsto_atTop] at h_bdd
  obtain ⟨N, hN⟩ := h_bdd 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt (‖(H 0) 0‖ + 1)
  have h1 := hN (max N M) (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at h1
  have h2 : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  linarith
