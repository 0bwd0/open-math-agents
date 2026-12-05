import OMAStatements.S_mo_293113
open OMA.S_mo_293113

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def p (u : SU2) (i : Fin 2) : Mat :=
  (u : Mat) * E i * star (u : Mat)

private lemma e_add : E 0 + E 1 = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]

private lemma p_add (u : SU2) : p u 0 + p u 1 = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp u.property).1
  unfold p
  rw [← add_mul, ← mul_add, e_add, mul_one]
  exact hu

private lemma small_bound (N : ℕ) (hN : N ≤ 2) (g : Fin N → SU2) :
    Module.finrank ℂ (Submodule.span ℂ (ops g)) < 4 := by
  classical
  let f : Option (Fin N) → Mat
    | none => 1
    | some a => p (g a) 0
  let S := Submodule.span ℂ (Set.range f)
  have hle : Submodule.span ℂ (ops g) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change p (g a) i ∈ S
    have h0 : p (g a) 0 ∈ S :=
      Submodule.subset_span (Set.mem_range_self (f := f) (some a))
    have h1 : (1 : Mat) ∈ S :=
      Submodule.subset_span (Set.mem_range_self (f := f) none)
    fin_cases i
    · exact h0
    · have he : p (g a) 1 = 1 - p (g a) 0 := by
        rw [eq_sub_iff_add_eq, add_comm, p_add]
      exact he ▸ S.sub_mem h1 h0
  have hc := finrank_span_le_card (Set.range f) (R := ℂ)
  have hcard : (Set.range f).toFinset.card ≤ N + 1 := by
    rw [Set.toFinset_card]
    simpa only [Fintype.card_option, Fintype.card_fin] using
      Fintype.card_le_of_surjective (Set.rangeFactorization f)
        Set.rangeFactorization_surjective
  exact lt_of_le_of_lt ((Submodule.finrank_mono hle).trans (hc.trans hcard)) (by omega)

private noncomputable def rmat : Mat := !![(3 / 5 : ℂ), -(4 / 5); 4 / 5, 3 / 5]

private noncomputable def cmat : Mat := !![(3 / 5 : ℂ), (4 / 5) * Complex.I;
  (4 / 5) * Complex.I, 3 / 5]

private noncomputable def realU : SU2 := ⟨rmat, by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofNat]
  · norm_num [rmat, Matrix.det_fin_two]⟩

private noncomputable def complexU : SU2 := ⟨cmat, by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofNat] <;>
      ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
  · norm_num [cmat, Matrix.det_fin_two]
    linear_combination -(16 / 25 : ℂ) * Complex.I_mul_I⟩

private def xmat : Mat := !![0, 1; 1, 0]

private def ymat : Mat := !![0, -Complex.I; Complex.I, 0]

private noncomputable def dmat : Mat := (9 / 25 : ℂ) • E 0 + (16 / 25 : ℂ) • E 1

private lemma p_real : p realU 0 = dmat + (12 / 25 : ℂ) • xmat := by
  ext i j
  simp only [p, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [realU, rmat, E, xmat, dmat,
      Matrix.single_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofNat]

private lemma p_complex : p complexU 0 = dmat + (12 / 25 : ℂ) • ymat := by
  ext i j
  simp only [p, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [complexU, cmat, E, ymat, dmat,
      Matrix.single_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofNat] <;> ring_nf
  all_goals norm_num [pow_two, Complex.I_mul_I]

private lemma single01 : Matrix.single 0 1 (1 : ℂ) =
    (1 / 2 : ℂ) • (xmat + Complex.I • ymat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [xmat, ymat, Matrix.single_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.I_mul_I]

private lemma single10 : Matrix.single 1 0 (1 : ℂ) =
    (1 / 2 : ℂ) • (xmat - Complex.I • ymat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [xmat, ymat, Matrix.single_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.I_mul_I]

private lemma large_bound :
    ∃ g : Fin 3 → SU2, Module.finrank ℂ (Submodule.span ℂ (ops g)) = 4 := by
  let g : Fin 3 → SU2 := ![1, realU, complexU]
  refine ⟨g, ?_⟩
  let S := Submodule.span ℂ (ops g)
  have hp (i : Fin 2) (a : Fin 3) : p (g a) i ∈ S :=
    Submodule.subset_span ⟨(i, a), rfl⟩
  have he (i : Fin 2) : E i ∈ S := by
    have hi := hp i 0
    change (1 : Mat) * E i * star (1 : Mat) ∈ S at hi
    simpa using hi
  have hd : dmat ∈ S :=
    S.add_mem (S.smul_mem _ (he 0)) (S.smul_mem _ (he 1))
  have hm (A : Mat) (hA : dmat + (12 / 25 : ℂ) • A ∈ S) : A ∈ S := by
    have h := S.smul_mem (25 / 12 : ℂ) (S.sub_mem hA hd)
    rw [add_sub_cancel_left, smul_smul] at h
    norm_num at h
    exact h
  have hx : xmat ∈ S := by
    have h := hp 0 1
    change p realU 0 ∈ S at h
    rw [p_real] at h
    exact hm _ h
  have hy : ymat ∈ S := by
    have h := hp 0 2
    change p complexU 0 ∈ S at h
    rw [p_complex] at h
    exact hm _ h
  have hs (i j : Fin 2) : Matrix.single i j (1 : ℂ) ∈ S := by
    fin_cases i <;> fin_cases j
    · exact he 0
    · change Matrix.single (0 : Fin 2) 1 (1 : ℂ) ∈ S
      rw [single01]
      exact S.smul_mem _ (S.add_mem hx (S.smul_mem _ hy))
    · change Matrix.single (1 : Fin 2) 0 (1 : ℂ) ∈ S
      rw [single10]
      exact S.smul_mem _ (S.sub_mem hx (S.smul_mem _ hy))
    · exact he 1
  have htop : S = ⊤ := by
    apply top_le_iff.mp
    intro A _
    rw [Matrix.matrix_eq_sum_single A]
    apply S.sum_mem
    intro i _
    apply S.sum_mem
    intro j _
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using S.smul_mem (A i j) (hs i j)
  change Module.finrank ℂ S = 4
  rw [htop, finrank_top, Module.finrank_matrix]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_293113.main := by
  exact ⟨small_bound, large_bound⟩
