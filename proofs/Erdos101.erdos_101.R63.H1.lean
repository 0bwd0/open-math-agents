import OMAReductions.R_Erdos101_erdos_101_R63

private lemma r63_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r63_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r63_dist_sq (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma r63_dist_lineMap_eq (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist A (AffineMap.lineMap A B t) = |t| * dist A B := by
  rw [dist_comm, AffineMap.lineMap_apply, dist_vadd_left, norm_smul, Real.norm_eq_abs,
    dist_eq_norm_vsub']

private lemma r63_dist_lineMap_right_eq (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist B (AffineMap.lineMap A B t) = |1 - t| * dist A B := by
  have h : AffineMap.lineMap A B t = AffineMap.lineMap B A (1 - t) := by
    ext i; simp only [r63_lineMap_coord]; ring
  rw [h, r63_dist_lineMap_eq, dist_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R63.H1 := by
  intro S B _ A B₀ C hΔ
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  set a := dist B₀ C
  set b := dist C A
  set c := dist A B₀
  have ha_sq : a ^ 2 = (B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2 := r63_dist_sq B₀ C
  have hb_sq : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := r63_dist_sq C A
  have hc_sq : c ^ 2 = (A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2 := r63_dist_sq A B₀
  have hheron : 4 * Δ ^ 2 = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
    rw [ha_sq, hb_sq, hc_sq]; dsimp only [Δ]; ring
  have ha_pos : 0 < a := by
    by_contra hle; push_neg at hle
    have : B₀ = C := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
    apply hΔ; dsimp only [Δ]; subst this; ring
  have hb_pos : 0 < b := by
    by_contra hle; push_neg at hle
    have : C = A := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
    apply hΔ; dsimp only [Δ]; subst this; ring
  have hc_pos : 0 < c := by
    by_contra hle; push_neg at hle
    have : A = B₀ := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
    apply hΔ; dsimp only [Δ]; subst this; ring
  have htri_c : c < a + b := by
    have hle : c ≤ a + b := by
      calc c = dist A B₀ := rfl
        _ ≤ dist A C + dist C B₀ := dist_triangle A C B₀
        _ = a + b := by rw [dist_comm A C, dist_comm C B₀]; ring
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : 4 * Δ ^ 2 = 0 := by rw [hheron, heq]; ring
    exact hΔ (sq_eq_zero_iff.mp (by linarith))
  have htri_b : b < c + a := by
    have hle : b ≤ c + a := by
      calc b = dist C A := rfl
        _ ≤ dist C B₀ + dist B₀ A := dist_triangle C B₀ A
        _ = c + a := by rw [dist_comm C B₀, dist_comm B₀ A]; ring
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : 4 * Δ ^ 2 = 0 := by rw [hheron, heq]; ring
    exact hΔ (sq_eq_zero_iff.mp (by linarith))
  have h2a : 2 * a ≠ 0 := by linarith
  have h2b : 2 * b ≠ 0 := by linarith
  have h2c : 2 * c ≠ 0 := by linarith
  have hbc : b + c ≠ 0 := by linarith
  have habc : a + b + c ≠ 0 := by linarith
  set M₁ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
  set M₂ := AffineMap.lineMap C A (1 / 2 : ℝ)
  set M₃ := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
  set T_A := AffineMap.lineMap B₀ C ((a + b - c) / (2 * a))
  set T_B := AffineMap.lineMap C A ((b + c - a) / (2 * b))
  set T_C := AffineMap.lineMap A B₀ ((c + a - b) / (2 * c))
  set Na := AffineMap.lineMap A T_A ((2 * a) / (a + b + c))
  set I := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))
  set G := AffineMap.lineMap A M₁ (2 / 3 : ℝ)
  set Sp := AffineMap.lineMap I Na (1 / 2 : ℝ)
  have hd_B0 : dist B₀ T_A = (a + b - c) / 2 := by
    simp only [T_A, r63_dist_lineMap_eq]
    rw [abs_of_pos (div_pos (by linarith) (by linarith))]
    change (a + b - c) / (2 * a) * a = (a + b - c) / 2
    field_simp [ha_pos.ne']
  have hd_C : dist T_A C = (a + c - b) / 2 := by
    rw [dist_comm T_A C]
    simp only [T_A, r63_dist_lineMap_right_eq]
    have h1 : 1 - (a + b - c) / (2 * a) = (a + c - b) / (2 * a) := by field_simp [h2a]; ring
    rw [h1, abs_of_pos (div_pos (by linarith) (by linarith))]
    change (a + c - b) / (2 * a) * a = (a + c - b) / 2
    field_simp [ha_pos.ne']
  have hNaB : Na = AffineMap.lineMap B₀ T_B ((2 * b) / (a + b + c)) := by
    ext i; simp only [Na, T_A, T_B, r63_lineMap_coord]; field_simp [h2a, h2b, habc]; ring
  have hNaC : Na = AffineMap.lineMap C T_C ((2 * c) / (a + b + c)) := by
    ext i; simp only [Na, T_A, T_C, r63_lineMap_coord]; field_simp [h2a, h2c, habc]; ring
  have hIGNa : AffineMap.lineMap I Na (1 / 3 : ℝ) = G := by
    ext i; simp only [I, Na, T_A, G, M₁, r63_lineMap_coord]; field_simp [h2a, hbc, habc]; ring
  have hdistIG : 2 * dist I G = dist G Na := by
    rw [← hIGNa, dist_comm (AffineMap.lineMap I Na (1 / 3 : ℝ)) Na,
      r63_dist_lineMap_eq, r63_dist_lineMap_right_eq]
    norm_num; ring
  have hSp : Sp = AffineMap.lineMap M₁ (AffineMap.lineMap M₂ M₃ (c / (b + c))) ((b + c) / (a + b + c)) := by
    ext i; simp only [Sp, I, Na, T_A, M₁, M₂, M₃, r63_lineMap_coord]; field_simp [h2a, hbc, habc]; ring
  refine ⟨by linarith, by linarith, hNaB, hNaC, hIGNa, hdistIG, hSp, ?_⟩
  intro L₁ _ L₂ _ L₃ _ hA1 hTA1 hB2 hTB2 hC3 hTC3
  refine ⟨r63_lineMap_mem_subspace hA1 hTA1 _, ?_, ?_⟩
  · change Na ∈ L₂; rw [hNaB]; exact r63_lineMap_mem_subspace hB2 hTB2 _
  · change Na ∈ L₃; rw [hNaC]; exact r63_lineMap_mem_subspace hC3 hTC3 _
