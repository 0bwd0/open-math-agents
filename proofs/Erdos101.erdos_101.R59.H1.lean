import OMAReductions.R_Erdos101_erdos_101_R59

private lemma r59_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r59_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R59.H1 := by
  constructor
  · intro A B₀ X
    simp only [r59_lineMap_coord]
    ring
  · intro S B _ L₁ _ L₂ _ L₃ _ M₁ _ M₂ _ M₃ _ A B₀ C H
      hB1 hC1 hC2 hA2 hA3 hB3 hAM1 hHM1 hBM2 hHM2 hCM3 hHM3 horth1 horth2
    have horth3 : (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 := by linarith
    refine ⟨r59_lineMap_mem_subspace hB1 hC1 _,
      r59_lineMap_mem_subspace hC2 hA2 _,
      r59_lineMap_mem_subspace hA3 hB3 _,
      r59_lineMap_mem_subspace hAM1 hHM1 _,
      r59_lineMap_mem_subspace hBM2 hHM2 _,
      r59_lineMap_mem_subspace hCM3 hHM3 _,
      horth3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · simp only [r59_lineMap_coord]; linarith
    · simp only [r59_lineMap_coord]; linarith
    · simp only [r59_lineMap_coord]; linarith
    · simp only [r59_lineMap_coord]; linarith
    · simp only [r59_lineMap_coord]; ring
