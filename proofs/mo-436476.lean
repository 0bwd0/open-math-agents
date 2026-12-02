import OMAStatements.S_mo_436476
import Mathlib

open scoped ContDiff
open Polynomial Set
open OMA.S_mo_436476

namespace OMA.P_mo_436476

/-- Rank-one style perturbation: if `M * N = N` and `N * N = 0` then `M + N` and `M` have the same
characteristic polynomial. -/
theorem cp_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (h1 : M * N = N) (h2 : N * N = 0) :
    (M + N).charpoly = M.charpoly := by
  set s : Matrix (Fin n) (Fin n) ℝ[X] := Matrix.scalar (Fin n) (X : ℝ[X]) with hs
  set A := (C : ℝ →+* ℝ[X]).mapMatrix M with hA
  set B := (C : ℝ →+* ℝ[X]).mapMatrix N with hB
  have hAB : A * B = B := by rw [hA, hB, ← map_mul, h1]
  have hsA : s * A = A * s := (Matrix.scalar_commute _ (fun r => Commute.all _ _) _)
  have hcm : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.charmatrix = s - (C : ℝ →+* ℝ[X]).mapMatrix P := by
    intro P; ext i j; simp [Matrix.charmatrix_apply, hs, Matrix.sub_apply]
  have key : (s - 1) * (M + N).charmatrix = M.charmatrix * ((s - 1) - B) := by
    rw [hcm, hcm, map_add, ← hA, ← hB]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, hAB, hsA]
    abel
  have hdet1 : (s - 1).det = (X - 1 : ℝ[X]) ^ n := by
    have : s - 1 = Matrix.scalar (Fin n) (X - 1 : ℝ[X]) := by
      rw [hs, map_sub, map_one]
    rw [this]; simp
  have hNnil : N.charpoly = X ^ n := by
    have hn : IsNilpotent N := ⟨2, by rw [pow_two, h2]⟩
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn
    rw [IsNilpotent.eq_zero this |> sub_eq_zero.mp]; simp
  have hdet2 : ((s - 1) - B).det = (X - 1 : ℝ[X]) ^ n := by
    have : (s - 1) - B = (Polynomial.compRingHom (X - 1 : ℝ[X])).mapMatrix N.charmatrix := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.charmatrix_apply, hs, hB, Matrix.sub_apply]
      · simp [Matrix.charmatrix_apply, hs, hB, Matrix.sub_apply, h, Matrix.one_apply]
    rw [this, ← RingHom.map_det]
    change (N.charpoly).comp (X - 1) = _
    rw [hNnil]; simp
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, hdet1, hdet2] at this
  have hne : (X - 1 : ℝ[X]) ^ n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero 1)
  unfold Matrix.charpoly
  rw [mul_comm (M.charmatrix.det)] at this
  exact mul_left_cancel₀ hne this

/-- Uniqueness for linear ODEs with continuous coefficients, forward in time. -/
theorem lin_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (f g : ℝ → E)
    (hf : ∀ t, HasDerivAt f (A t (f t)) t) (hg : ∀ t, HasDerivAt g (A t (g t)) t)
    (h0 : f 0 = g 0) (T : ℝ) (hT : 0 ≤ T) : f T = g T := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  have hv : ∀ t ∈ Ico (0:ℝ) T, LipschitzOnWith (Real.toNNReal C) (fun x => A t x) univ := by
    intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply (A t).lipschitz.weaken
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    exact le_max_of_le_left (hC t (Ico_subset_Icc_self ht))
  exact ODE_solution_unique_of_mem_Icc_right hv
    (HasDerivAt.continuousOn fun t _ => hf t) (fun t _ => (hf t).hasDerivWithinAt)
    (fun _ _ => trivial)
    (HasDerivAt.continuousOn fun t _ => hg t) (fun t _ => (hg t).hasDerivWithinAt)
    (fun _ _ => trivial) h0 ⟨hT, le_rfl⟩


/-- Continuity of `smulRight` along continuous curves. -/
theorem smr_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ → E →L[ℝ] ℝ) (b : ℝ → E)
  (hc : Continuous c) (hb : Continuous b) : Continuous fun t => (c t).smulRight (b t) :=
  (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp₂ hc hb

/-- The main claim. -/
theorem mainP : ∀ (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (γ : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ γ → (∀ x, 0 < γ x) →
    ∀ (T : ℝ), 0 < T → ∀ (ubar : ℝ → (Fin n → ℝ)),
    (∀ t, HasDerivAt ubar (γ (ubar t) • F (ubar t)) t) →
    (∀ t, ubar (t + T) = ubar t) →
    ∀ (Φ₁ Φ₂ : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))),
    (∀ t, HasDerivAt Φ₁
      (((fderiv ℝ γ (ubar t)).smulRight (F (ubar t)) +
        γ (ubar t) • fderiv ℝ F (ubar t)).comp (Φ₁ t)) t) →
    Φ₁ 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ) →
    (∀ t, HasDerivAt Φ₂ ((γ (ubar t) • fderiv ℝ F (ubar t)).comp (Φ₂ t)) t) →
    Φ₂ 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ) →
    LinearMap.charpoly ((Φ₁ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      LinearMap.charpoly
        ((Φ₂ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  intro n F γ hF hγ hγpos T hT ubar hu hper Φ₁ Φ₂ hΦ₁ hΦ₁0 hΦ₂ hΦ₂0
  have hucont : Continuous ubar := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hdF : Continuous fun t => fderiv ℝ F (ubar t) :=
    (hF.continuous_fderiv (by simp)).comp hucont
  have hdγ : Continuous fun t => fderiv ℝ γ (ubar t) :=
    (hγ.continuous_fderiv (by simp)).comp hucont
  have hgc : Continuous fun t => γ (ubar t) := hγ.continuous.comp hucont
  have hbc : Continuous fun t => F (ubar t) := hF.continuous.comp hucont
  have hAc : Continuous fun t => γ (ubar t) • fderiv ℝ F (ubar t) := hgc.smul hdF
  have hB1c : Continuous fun t => (fderiv ℝ γ (ubar t)).smulRight (F (ubar t)) +
        γ (ubar t) • fderiv ℝ F (ubar t) := (smr_cont _ _ hdγ hbc).add hAc
  have hΦ₁c : Continuous Φ₁ := continuous_iff_continuousAt.2 fun t => (hΦ₁ t).continuousAt
  -- derivative of b
  have hb : ∀ t, HasDerivAt (fun t => F (ubar t))
      ((γ (ubar t) • fderiv ℝ F (ubar t)) (F (ubar t))) t := by
    intro t
    have := ((hF.differentiable (by simp)) (ubar t)).hasFDerivAt.comp_hasDerivAt t (hu t)
    refine this.congr_deriv ?_
    rw [map_smul]; rfl
  have hg : ∀ t, HasDerivAt (fun t => γ (ubar t))
      ((fderiv ℝ γ (ubar t)) (γ (ubar t) • F (ubar t))) t := by
    intro t
    exact ((hγ.differentiable (by simp)) (ubar t)).hasFDerivAt.comp_hasDerivAt t (hu t)
  have hbT : F (ubar T) = F (ubar 0) := by rw [← hper 0, zero_add]
  have hgT : γ (ubar T) = γ (ubar 0) := by rw [← hper 0, zero_add]
  -- Φ₂ T b0 = b0
  have h2b : Φ₂ T (F (ubar 0)) = F (ubar 0) := by
    have := lin_unique _ hAc (fun t => Φ₂ t (F (ubar 0))) (fun t => F (ubar t))
      (fun t => by
        have := (hΦ₂ t).clm_apply (hasDerivAt_const t (F (ubar 0)))
        simpa using this) hb (by simp [hΦ₂0]) T hT.le
    rw [this, hbT]
  -- Φ₁ T b0 = b0
  have h1b : Φ₁ T (F (ubar 0)) = F (ubar 0) := by
    have := lin_unique _ hB1c (fun t => Φ₁ t (γ (ubar 0) • F (ubar 0)))
      (fun t => γ (ubar t) • F (ubar t))
      (fun t => by
        have := (hΦ₁ t).clm_apply (hasDerivAt_const t (γ (ubar 0) • F (ubar 0)))
        simpa using this)
      (fun t => by
        have := (hg t).smul (hb t)
        refine this.congr_deriv ?_
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, map_smul]
        rw [smul_add, smul_assoc]
        abel)
      (by simp [hΦ₁0]) T hT.le
    rw [map_smul, hgT, hbT] at this
    exact smul_right_injective _ (hγpos (ubar 0)).ne' this
  -- the difference has range in span b0
  have hD : ∀ ξ, ∃ r : ℝ, Φ₁ T ξ - Φ₂ T ξ = r • F (ubar 0) := by
    intro ξ
    set ℓ : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, fderiv ℝ γ (ubar s) (Φ₁ s ξ) with hℓ
    have hcont : Continuous fun s => fderiv ℝ γ (ubar s) (Φ₁ s ξ) :=
      hdγ.clm_apply (hΦ₁c.clm_apply continuous_const)
    have hℓd : ∀ t, HasDerivAt ℓ (fderiv ℝ γ (ubar t) (Φ₁ t ξ)) t :=
      fun t => (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine ⟨ℓ T, ?_⟩
    have := lin_unique _ hAc (fun t => Φ₁ t ξ - ℓ t • F (ubar t)) (fun t => Φ₂ t ξ)
      (fun t => by
        have h1 := (hΦ₁ t).clm_apply (hasDerivAt_const t ξ)
        have h2 := (hℓd t).smul (hb t)
        refine (h1.sub h2).congr_deriv ?_
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, map_sub, map_smul, map_zero, add_zero]
        abel)
      (fun t => by
        have := (hΦ₂ t).clm_apply (hasDerivAt_const t ξ)
        simpa using this)
      (by simp [hℓ, hΦ₁0, hΦ₂0]) T hT.le
    rw [← this, hbT]; abel
  -- linear algebra
  set L1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Φ₁ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  set L2 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Φ₂ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have e1 : L2 * (L1 - L2) = L1 - L2 := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨r, hr⟩ := hD ξ
    simp only [Module.End.mul_apply, LinearMap.sub_apply, L1, L2, ContinuousLinearMap.coe_coe]
    rw [hr, map_smul, h2b]
  have e2 : (L1 - L2) * (L1 - L2) = 0 := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨r, hr⟩ := hD ξ
    simp only [Module.End.mul_apply, LinearMap.sub_apply, L1, L2, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply]
    rw [hr, map_smul, map_smul, h1b, h2b, sub_self]
  have hL : L1 = L2 + (L1 - L2) := by abel
  rw [← LinearMap.charpoly_toMatrix L1 (Pi.basisFun ℝ (Fin n)),
    ← LinearMap.charpoly_toMatrix L2 (Pi.basisFun ℝ (Fin n)), hL, map_add]
  apply cp_eq
  · rw [← LinearMap.toMatrix_mul, e1]
  · rw [← LinearMap.toMatrix_mul, e2, map_zero]

end OMA.P_mo_436476

theorem OMA.solution : type_of% @OMA.S_mo_436476.main := OMA.P_mo_436476.mainP
