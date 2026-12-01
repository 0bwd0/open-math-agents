import OMAStatements.S_mo_308418

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308418.main) := by
  intro H
  let e : ℕ → BoundedContinuousFunction ℕ ℝ := fun n =>
    ⟨⟨fun k => if k = n then 1 else 0, continuous_of_discreteTopology⟩, 2, fun x y => by
      dsimp
      split_ifs <;> norm_num⟩
  have he_norm_le : ∀ n : ℕ, ‖e n‖ ≤ 1 := by
    intro n
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    dsimp [e]
    split_ifs <;> norm_num
  have he0_norm_ge : 1 ≤ ‖e 0‖ := by
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (e 0) 0
    simpa [e] using h1
  have he_ind : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 := congrArg (fun f : BoundedContinuousFunction ℕ ℝ => f i) hc
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply] at h0
    have hsum : ∑ j ∈ s, c j * (e j) i = c i := by
      rw [Finset.sum_eq_single i]
      · dsimp [e]; simp
      · intro j _ hji
        dsimp [e]; simp [hji.symm]
      · intro hi'
        exact absurd hi hi'
    rw [hsum] at h0
    exact h0
  let D₀ : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) := Submodule.span ℝ (Set.range e)
  let b : Module.Basis ℕ ℝ D₀ := Module.Basis.span he_ind
  have hb_apply : ∀ n : ℕ, (b n : BoundedContinuousFunction ℕ ℝ) = e n := fun n =>
    congrArg Subtype.val (Module.Basis.span_apply he_ind n)
  let D : ℝ → Submodule ℝ (BoundedContinuousFunction ℕ ℝ) := fun _ => D₀
  let A : (s : ℝ) → D s →ₗ[ℝ] (BoundedContinuousFunction ℕ ℝ) := fun s =>
    b.constr ℝ fun n => if n = 0 then s • e 0 else (n : ℝ) • e 0
  have hA_unb : ∀ s : ℝ, ¬ ∃ C : ℝ, ∀ v : D s, ‖A s v‖ ≤ C * ‖(v : BoundedContinuousFunction ℕ ℝ)‖ := by
    intro s ⟨C, hC⟩
    let n : ℕ := max 1 (Nat.ceil C + 1)
    have hn1 : n ≠ 0 := by omega
    have hnC : C < (n : ℝ) := by
      have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have h2 : Nat.ceil C + 1 ≤ n := le_max_right _ _
      have h3 : (Nat.ceil C : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hv := hC (b n)
    have hAb : A s (b n) = (n : ℝ) • e 0 := by
      simp [A, Module.Basis.constr_basis, hn1]
    rw [hAb, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hb_apply n] at hv
    have hleft : (n : ℝ) ≤ (n : ℝ) * ‖e 0‖ :=
      le_mul_of_one_le_right (Nat.cast_nonneg n) he0_norm_ge
    have hright : C * ‖e n‖ ≤ max C 0 := by
      by_cases hC0 : 0 ≤ C
      · exact (mul_le_of_le_one_right hC0 (he_norm_le n)).trans (le_max_left _ _)
      · have hneg : C * ‖e n‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) (norm_nonneg _)
        exact hneg.trans (le_max_right _ _)
    have hle : (n : ℝ) ≤ max C 0 := hleft.trans (hv.trans hright)
    have hpos : (0 : ℝ) < n := by positivity
    rcases le_max_iff.mp hle with hleC | hle0 <;> linarith
  have hx0 : ∀ (_ : Fin 1) (_ : ℝ), e 0 ∈ D₀ := fun _ _ => Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨h, hh⟩ := H ℝ (BoundedContinuousFunction ℕ ℝ) D A hA_unb 1 (fun _ => e 0)
    (fun _ => Set.univ) hx0 (fun _ => MeasurableSet.univ)
  have hh_eq : ∀ s : ℝ, h s = s • e 0 := by
    intro s
    have hs := hh s
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Set.indicator_univ] at hs
    have h0 : (⟨e 0, hx0 0 s⟩ : D₀) = b 0 := Subtype.ext (hb_apply 0).symm
    rw [hs, h0]
    simp [A, Module.Basis.constr_basis]
  have hfin : (Set.range (fun s : ℝ => s • e 0)).Finite := by
    refine (SimpleFunc.finite_range h).subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s, hh_eq s⟩
  have hinj : Function.Injective (fun s : ℝ => s • e 0) := by
    intro s₁ s₂ hs
    have h0 := congrArg (fun f : BoundedContinuousFunction ℕ ℝ => f 0) hs
    simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
    dsimp [e] at h0
    simpa using h0
  exact (Set.infinite_range_of_injective hinj) hfin
