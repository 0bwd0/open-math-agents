import OMAStatements.S_mo_366542

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  intro gap
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hy_sq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hinner_yy : inner 𝕜 y y = (‖y‖ : 𝕜) ^ 2 := inner_self_eq_norm_sq_to_K y
  have hre : RCLike.re (inner 𝕜 ((inner 𝕜 y x) • y) ((inner 𝕜 y y) • x)) =
      ‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_right, hinner_yy]
    have hmul : (starRingEnd 𝕜) (inner 𝕜 y x) * ((‖y‖ : 𝕜) ^ 2 * inner 𝕜 y x) =
        ((‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 : ℝ) : 𝕜) := by
      calc (starRingEnd 𝕜) (inner 𝕜 y x) * ((‖y‖ : 𝕜) ^ 2 * inner 𝕜 y x)
          = (‖y‖ : 𝕜) ^ 2 * (inner 𝕜 y x * (starRingEnd 𝕜) (inner 𝕜 y x)) := by ring
        _ = (‖y‖ : 𝕜) ^ 2 * ((‖inner 𝕜 y x‖ : 𝕜) ^ 2) := by rw [RCLike.mul_conj]
        _ = ((‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
    rw [hmul, RCLike.ofReal_re]
  have hsub_sq : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 =
      ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2) := by
    rw [@norm_sub_sq 𝕜, norm_smul, norm_smul, hre, hinner_yy, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg y)]
    ring
  have h_id : ‖inner 𝕜 y x‖ ^ 2 + gap = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
    dsimp only [gap]
    rw [hsub_sq]
    field_simp [ne_of_gt hy_sq_pos]
    ring
  refine ⟨h_id, by dsimp only [gap]; positivity, ?_⟩
  have hgap_pos : 0 < gap ↔ (inner 𝕜 y x) • y - (inner 𝕜 y y) • x ≠ 0 := by
    dsimp only [gap]
    rw [div_pos_iff_of_pos_right hy_sq_pos, sq_pos_iff, norm_ne_zero_iff]
  rw [hgap_pos, not_iff_not]
  constructor
  · intro h0
    have hyy_ne : inner 𝕜 y y ≠ 0 := by
      rw [hinner_yy]
      exact pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hy_norm)
    refine ⟨(inner 𝕜 y y)⁻¹ * inner 𝕜 y x, ?_⟩
    have hsmul : (inner 𝕜 y y) • x = (inner 𝕜 y x) • y := (sub_eq_zero.mp h0).symm
    calc x = (inner 𝕜 y y)⁻¹ • ((inner 𝕜 y y) • x) := (inv_smul_smul₀ hyy_ne x).symm
      _ = (inner 𝕜 y y)⁻¹ • ((inner 𝕜 y x) • y) := by rw [hsmul]
      _ = ((inner 𝕜 y y)⁻¹ * inner 𝕜 y x) • y := smul_smul _ _ _
  · rintro ⟨c, rfl⟩
    rw [inner_smul_right, mul_comm c (inner 𝕜 y y), smul_smul, sub_self]
