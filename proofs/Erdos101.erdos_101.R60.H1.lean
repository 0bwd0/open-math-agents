import OMAReductions.R_Erdos101_erdos_101_R60

private lemma r60_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r60_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r60_dist_lineMap_sub (p₀ p₃ : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    dist (AffineMap.lineMap p₀ p₃ u) (AffineMap.lineMap p₀ p₃ v) = |v - u| * dist p₀ p₃ := by
  have h : AffineMap.lineMap p₀ p₃ v -ᵥ AffineMap.lineMap p₀ p₃ u = (v - u) • (p₃ -ᵥ p₀) := by
    ext i
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r60_lineMap_coord]
    ring
  rw [dist_eq_norm_vsub', h, norm_smul, Real.norm_eq_abs, dist_eq_norm_vsub']

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  intro S B _ L₁ _ L₂ _ L₃ _ A B₀ C
  dsimp only
  intro hA1 hM1 hB2 hM2 hC3 hM3
  set M₁ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
  set M₂ := AffineMap.lineMap C A (1 / 2 : ℝ)
  set M₃ := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
  set G := AffineMap.lineMap A M₁ (2 / 3 : ℝ)
  set A' := AffineMap.lineMap A M₁ (2 : ℝ)
  set B₀' := AffineMap.lineMap B₀ M₂ (2 : ℝ)
  set C' := AffineMap.lineMap C M₃ (2 : ℝ)
  have hGB : G = AffineMap.lineMap B₀ M₂ (2 / 3 : ℝ) := by
    ext i; simp only [G, M₁, M₂, r60_lineMap_coord]; ring
  have hGC : G = AffineMap.lineMap C M₃ (2 / 3 : ℝ) := by
    ext i; simp only [G, M₁, M₃, r60_lineMap_coord]; ring
  have hGA' : G = AffineMap.lineMap A' A (2 / 3 : ℝ) := by
    ext i; simp only [G, A', r60_lineMap_coord]; ring
  have hmidA : AffineMap.lineMap B₀' C' (1 / 2 : ℝ) = A := by
    ext i; simp only [B₀', C', M₂, M₃, r60_lineMap_coord]; ring
  have hmidB : AffineMap.lineMap C' A' (1 / 2 : ℝ) = B₀ := by
    ext i; simp only [C', A', M₃, M₁, r60_lineMap_coord]; ring
  have hmidC : AffineMap.lineMap A' B₀' (1 / 2 : ℝ) = C := by
    ext i; simp only [A', B₀', M₁, M₂, r60_lineMap_coord]; ring
  have harea1 : 4 * ((M₂ 0 - M₁ 0) * (M₃ 1 - M₁ 1) - (M₂ 1 - M₁ 1) * (M₃ 0 - M₁ 0)) =
      (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) := by
    simp only [M₁, M₂, M₃, r60_lineMap_coord]; ring
  have harea2 : (B₀' 0 - A' 0) * (C' 1 - A' 1) - (B₀' 1 - A' 1) * (C' 0 - A' 0) =
      4 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    simp only [A', B₀', C', M₁, M₂, M₃, r60_lineMap_coord]; ring
  have hdAG : dist A G = (2 / 3 : ℝ) * dist A M₁ := by
    have h := r60_dist_lineMap_sub A M₁ (0 : ℝ) (2 / 3 : ℝ)
    simp only [AffineMap.lineMap_apply_zero, sub_zero] at h
    rw [show |(2 / 3 : ℝ)| = 2 / 3 by norm_num] at h; exact h
  have hdGM : dist G M₁ = (1 / 3 : ℝ) * dist A M₁ := by
    have h := r60_dist_lineMap_sub A M₁ (2 / 3 : ℝ) (1 : ℝ)
    simp only [AffineMap.lineMap_apply_one] at h
    rw [show |(1 : ℝ) - 2 / 3| = 1 / 3 by norm_num] at h; exact h
  have hdMA' : dist M₁ A' = dist A M₁ := by
    have h := r60_dist_lineMap_sub A M₁ (1 : ℝ) (2 : ℝ)
    simp only [AffineMap.lineMap_apply_one] at h
    rw [show |(2 : ℝ) - 1| = 1 by norm_num, one_mul] at h; exact h
  have hdAA' : dist A A' = 2 * dist A M₁ := by
    have h := r60_dist_lineMap_sub A M₁ (0 : ℝ) (2 : ℝ)
    simp only [AffineMap.lineMap_apply_zero, sub_zero] at h
    rw [show |(2 : ℝ)| = 2 by norm_num] at h; exact h
  refine ⟨r60_lineMap_mem_subspace hA1 hM1 _,
    hGB ▸ r60_lineMap_mem_subspace hB2 hM2 _,
    hGC ▸ r60_lineMap_mem_subspace hC3 hM3 _,
    r60_lineMap_mem_subspace hA1 hM1 _,
    r60_lineMap_mem_subspace hB2 hM2 _,
    r60_lineMap_mem_subspace hC3 hM3 _,
    hGB, hGC, hGA', hmidA, hmidB, hmidC, harea1, harea2, ?_, ?_⟩
  · rw [hdAG, hdGM]; ring
  · rw [hdAG, hdMA', hdGM, hdAA']; ring
