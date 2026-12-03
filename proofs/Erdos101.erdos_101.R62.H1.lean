import OMAReductions.R_Erdos101_erdos_101_R62

private lemma r62_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r62_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r62_dist_sq (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma r62_dist_lineMap_eq (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist A (AffineMap.lineMap A B t) = |t| * dist A B := by
  rw [dist_comm, AffineMap.lineMap_apply, dist_vadd_left, norm_smul, Real.norm_eq_abs,
    dist_eq_norm_vsub']

private lemma r62_dist_lineMap_right_eq (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist B (AffineMap.lineMap A B t) = |1 - t| * dist A B := by
  have h : AffineMap.lineMap A B t = AffineMap.lineMap B A (1 - t) := by
    ext i; simp only [r62_lineMap_coord]; ring
  rw [h, r62_dist_lineMap_eq, dist_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R62.H1 := by
  intro S B _ A B₀ C hΔ
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  set a := dist B₀ C
  set b := dist C A
  set c := dist A B₀
  have ha_sq : a ^ 2 = (B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2 := r62_dist_sq B₀ C
  have hb_sq : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := r62_dist_sq C A
  have hc_sq : c ^ 2 = (A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2 := r62_dist_sq A B₀
  have hheron : 4 * Δ ^ 2 = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
    rw [ha_sq, hb_sq, hc_sq]; dsimp only [Δ]; ring
  have ha_pos : 0 < a := by
    by_contra hle; push_neg at hle
    have ha0 : a = 0 := le_antisymm hle dist_nonneg
    have hbc : B₀ = C := dist_eq_zero.mp ha0
    apply hΔ; dsimp only [Δ]; subst hbc; ring
  have hb_pos : 0 < b := by
    by_contra hle; push_neg at hle
    have hb0 : b = 0 := le_antisymm hle dist_nonneg
    have hca : C = A := dist_eq_zero.mp hb0
    apply hΔ; dsimp only [Δ]; subst hca; ring
  have hc_pos : 0 < c := by
    by_contra hle; push_neg at hle
    have hc0 : c = 0 := le_antisymm hle dist_nonneg
    have hab : A = B₀ := dist_eq_zero.mp hc0
    apply hΔ; dsimp only [Δ]; subst hab; ring
  have htri_a : a < b + c := by
    have hle : a ≤ b + c := by
      calc a = dist B₀ C := rfl
        _ ≤ dist B₀ A + dist A C := dist_triangle B₀ A C
        _ = b + c := by rw [dist_comm B₀ A, dist_comm A C]; ring
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : 4 * Δ ^ 2 = 0 := by rw [hheron, heq]; ring
    have hΔ0 : Δ = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hΔ hΔ0
  have hbc : b + c ≠ 0 := by linarith
  have hca : c + a ≠ 0 := by linarith
  have hab : a + b ≠ 0 := by linarith
  have habc : a + b + c ≠ 0 := by linarith
  have hbca : b + c - a ≠ 0 := by linarith
  set D_A := AffineMap.lineMap B₀ C (c / (b + c))
  set D_B := AffineMap.lineMap C A (a / (c + a))
  set D_C := AffineMap.lineMap A B₀ (b / (a + b))
  set I := AffineMap.lineMap A D_A ((b + c) / (a + b + c))
  set I_A := AffineMap.lineMap A D_A ((b + c) / (b + c - a))
  have hbis_dist : b * dist B₀ D_A = c * dist D_A C := by
    rw [dist_comm D_A C]
    simp only [D_A, r62_dist_lineMap_eq, r62_dist_lineMap_right_eq]
    have h1 : 1 - c / (b + c) = b / (b + c) := by field_simp [hbc]; ring
    rw [h1, abs_of_pos (div_pos hc_pos (by linarith)), abs_of_pos (div_pos hb_pos (by linarith))]
    field_simp [hbc]
  have hbis_dot : b * ((B₀ 0 - A 0) * (D_A 0 - A 0) + (B₀ 1 - A 1) * (D_A 1 - A 1)) =
      c * ((C 0 - A 0) * (D_A 0 - A 0) + (C 1 - A 1) * (D_A 1 - A 1)) := by
    have h0 : D_A 0 = (b * B₀ 0 + c * C 0) / (b + c) := by
      simp only [D_A, r62_lineMap_coord]; field_simp [hbc]; ring
    have h1 : D_A 1 = (b * B₀ 1 + c * C 1) / (b + c) := by
      simp only [D_A, r62_lineMap_coord]; field_simp [hbc]; ring
    rw [h0, h1]
    field_simp [hbc]
    linear_combination c ^ 2 * hb_sq - b ^ 2 * hc_sq
  have hI_B : I = AffineMap.lineMap B₀ D_B ((c + a) / (a + b + c)) := by
    ext i; simp only [I, D_A, D_B, r62_lineMap_coord]; field_simp [hbc, hca, habc]; ring
  have hI_C : I = AffineMap.lineMap C D_C ((a + b) / (a + b + c)) := by
    ext i; simp only [I, D_A, D_C, r62_lineMap_coord]; field_simp [hbc, hab, habc]; ring
  have hareaA : (a + b + c) * ((B₀ 0 - I 0) * (C 1 - I 1) - (B₀ 1 - I 1) * (C 0 - I 0)) = a * Δ := by
    simp only [I, D_A, Δ, r62_lineMap_coord]; field_simp [hbc, habc]; ring
  have hareaB : (a + b + c) * ((C 0 - I 0) * (A 1 - I 1) - (C 1 - I 1) * (A 0 - I 0)) = b * Δ := by
    simp only [I, D_A, Δ, r62_lineMap_coord]; field_simp [hbc, habc]; ring
  have hareaC : (a + b + c) * ((A 0 - I 0) * (B₀ 1 - I 1) - (A 1 - I 1) * (B₀ 0 - I 0)) = c * Δ := by
    simp only [I, D_A, Δ, r62_lineMap_coord]; field_simp [hbc, habc]; ring
  have hharm : dist A I * dist D_A I_A = dist I D_A * dist A I_A := by
    rw [dist_comm I D_A]
    simp only [I, I_A, r62_dist_lineMap_eq, r62_dist_lineMap_right_eq]
    have h1 : 1 - (b + c) / (b + c - a) = -a / (b + c - a) := by field_simp [hbca]; ring
    have h2 : 1 - (b + c) / (a + b + c) = a / (a + b + c) := by field_simp [habc]; ring
    rw [h1, h2]
    have hpos1 : 0 < (b + c) / (a + b + c) := div_pos (by linarith) (by linarith)
    have hpos2 : 0 < a / (b + c - a) := div_pos ha_pos (by linarith)
    have hpos3 : 0 < a / (a + b + c) := div_pos ha_pos (by linarith)
    have hpos4 : 0 < (b + c) / (b + c - a) := div_pos (by linarith) (by linarith)
    rw [show -a / (b + c - a) = -(a / (b + c - a)) by ring, abs_neg,
      abs_of_pos hpos1, abs_of_pos hpos2, abs_of_pos hpos3, abs_of_pos hpos4]
    ring
  refine ⟨htri_a, hbis_dist, hbis_dot, hI_B, hI_C, hareaA, hareaB, hareaC, hharm, ?_⟩
  intro L₁ _ L₂ _ L₃ _ hA1 hDA1 hB2 hDB2 hC3 hDC3
  refine ⟨r62_lineMap_mem_subspace hA1 hDA1 _, ?_, ?_, r62_lineMap_mem_subspace hA1 hDA1 _⟩
  · change I ∈ L₂; rw [hI_B]; exact r62_lineMap_mem_subspace hB2 hDB2 _
  · change I ∈ L₃; rw [hI_C]; exact r62_lineMap_mem_subspace hC3 hDC3 _
