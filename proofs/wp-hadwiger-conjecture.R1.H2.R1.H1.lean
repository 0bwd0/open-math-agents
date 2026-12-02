import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `wp-hadwiger-conjecture.R1.H2.R1.H1`

Any compact convex set `K ⊆ ℝ^n` with nonempty interior contains an open ball `Metric.ball c r`
with `0 < r`. Applying the invertible positive homothety-translation `x ↦ (2 / r) • x - (2 / r) • c`
produces a compact convex body `K'` containing `Metric.closedBall 0 1` with identical homothety
covering numbers `CoveredBy · m` and identical `IsParallelepiped` status.
-/

private lemma coveredBy_homothety_image {n m : ℕ} (a : ℝ) (u : Fin n → ℝ) (K : Set (Fin n → ℝ))
    (hcov : OMA.S_wp_hadwiger_conjecture.CoveredBy K m) :
    OMA.S_wp_hadwiger_conjecture.CoveredBy ((fun x : Fin n → ℝ => a • x + u) '' K) m := by
  rcases hcov with ⟨s, v, hs, hsub⟩
  refine ⟨s, fun i => a • v i + (1 - s i) • u, hs, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hmem := hsub hx
  rw [Set.mem_iUnion] at hmem ⊢
  rcases hmem with ⟨i, z, hz, hxz⟩
  refine ⟨i, a • z + u, ⟨z, hz, rfl⟩, ?_⟩
  rw [← hxz]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H1 := by
  intro n K hcomp hconv hint
  rcases hint with ⟨c, hc⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let a : ℝ := 2 / r
  have ha_pos : 0 < a := div_pos (by norm_num) hr
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let u : Fin n → ℝ := -(a • c)
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x => a • x + u
  let Tinv : (Fin n → ℝ) → (Fin n → ℝ) := fun y => a⁻¹ • y + c
  have hTTinv : ∀ y : Fin n → ℝ, T (Tinv y) = y := by
    intro y
    ext j
    simp only [T, Tinv, u, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ha_ne]
    ring
  have hTinvT : ∀ x : Fin n → ℝ, Tinv (T x) = x := by
    intro x
    ext j
    simp only [T, Tinv, u, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ha_ne]
    ring
  have hback : Tinv '' (T '' K) = K := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hTinvT z]
    · intro hx
      exact ⟨T x, ⟨x, hx, rfl⟩, hTinvT x⟩
  let lin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => a • v
      map_add' := fun v w => smul_add a v w
      map_smul' := fun s v => smul_comm a s v
      invFun := fun v => a⁻¹ • v
      left_inv := fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      right_inv := fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul] }
  let e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
    { toFun := T
      invFun := Tinv
      left_inv := hTinvT
      right_inv := hTTinv
      linear := lin
      map_vadd' := fun p v => by
        change T (v + p) = a • v + T p
        ext j
        simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  have he_img : e '' K = T '' K := rfl
  refine ⟨T '' K, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcomp.image (show Continuous T by
      dsimp only [T]
      fun_prop)
  · intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    refine ⟨t₁ • x₁ + t₂ • x₂, hconv hx₁ hx₂ ht₁ ht₂ hsum, ?_⟩
    ext j
    simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (t₁ * x₁ j + t₂ * x₂ j) + u j
        = a * (t₁ * x₁ j + t₂ * x₂ j) + (t₁ + t₂) * u j := by rw [hsum, one_mul]
      _ = t₁ * (a * x₁ j + u j) + t₂ * (a * x₂ j + u j) := by ring
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨Tinv y, interior_subset (hball ?_), hTTinv y⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Tinv y - c = a⁻¹ • y := by
      ext j
      simp only [Tinv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
    have hainv : a⁻¹ = r / 2 := by
      dsimp only [a]
      rw [inv_div]
    rw [hainv]
    nlinarith
  · intro m
    constructor
    · intro hcov'
      rw [← hback]
      exact coveredBy_homothety_image a⁻¹ c (T '' K) hcov'
    · intro hcov
      exact coveredBy_homothety_image a u K hcov
  · constructor
    · rintro ⟨f, hf⟩
      refine ⟨f.trans e.symm, ?_⟩
      have hsymm : e.symm '' (e '' K) = K := by
        rw [← Set.image_comp]
        have hcomp_id : (⇑e.symm ∘ ⇑e) = id := funext (fun x => e.symm_apply_apply x)
        rw [hcomp_id, Set.image_id]
      rw [← hsymm, he_img, hf, ← Set.image_comp]
      rfl
    · rintro ⟨f, hf⟩
      refine ⟨f.trans e, ?_⟩
      rw [← he_img, hf, ← Set.image_comp]
      rfl
