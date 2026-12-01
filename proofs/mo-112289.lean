import OMAStatements.S_mo_112289

open OMA.S_mo_112289 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112289.main) := by
  intro hmain
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, -1]
  let A : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b => if b then A₁ else A₀
  have hA₀_sq : A₀ ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hA₁_sq : A₁ ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₁, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdiag1 : IsDiagonalizable (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨1, by simp, ?_⟩
    simp [Matrix.isDiag_one]
  have hdiagA₀ : IsDiagonalizable A₀ := by
    refine ⟨1, by simp, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A₀] at hij ⊢
  have hdiagA₁ : IsDiagonalizable A₁ := by
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, -1]
    have hPP : P * P = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have hdetP : P.det = -1 := by simp [P, Matrix.det_fin_two]
    have hunitP : IsUnit P.det := by
      rw [hdetP]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hPinv : P⁻¹ = P := Matrix.inv_eq_right_inv hPP
    have hPAP : P⁻¹ * A₁ * P = A₀ := by
      rw [hPinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, A₁, A₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨P, hunitP, ?_⟩
    rw [hPAP]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A₀] at hij ⊢
  have hdiagA : ∀ b : Bool, IsDiagonalizable (A b) := by
    intro b
    cases b
    · exact hdiagA₀
    · exact hdiagA₁
  have hm : ∃ m : Bool → ℕ, (∀ i, 0 < m i) ∧ (∀ i, IsDiagonalizable (A i ^ m i)) ∧
      ∀ i j, A i ^ m i * A j ^ m j = A j ^ m j * A i ^ m i := by
    refine ⟨fun _ => 2, fun _ => by norm_num, ?_, ?_⟩
    · intro i
      cases i
      · simpa [A, hA₀_sq] using hdiag1
      · simpa [A, hA₁_sq] using hdiag1
    · intro i j
      have hsq : ∀ b, A b ^ 2 = 1 := fun b => by cases b <;> simp [A, hA₀_sq, hA₁_sq]
      simp [hsq]
  obtain ⟨C, hCunit, hmon⟩ := hmain 2 Bool A hdiagA hm
  obtain ⟨d₀, σ₀, hM₀⟩ := hmon false
  obtain ⟨d₁, σ₁, hM₁⟩ := hmon true
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCunit
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCunit
  let J : Matrix (Fin 2) (Fin 2) ℂ := A₀ * A₁
  have hJ : J = !![1, 2; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, A₀, A₁]
  have hprod : (diagonal d₀ * σ₀.permMatrix ℂ) * (diagonal d₁ * σ₁.permMatrix ℂ) =
      C⁻¹ * J * C := by
    rw [← hM₀, ← hM₁]
    simp only [A, Bool.false_eq_true, ↓reduceIte, J]
    calc (C⁻¹ * A₀ * C) * (C⁻¹ * A₁ * C)
        = C⁻¹ * A₀ * (C * C⁻¹) * A₁ * C := by simp [Matrix.mul_assoc]
      _ = C⁻¹ * (A₀ * A₁) * C := by rw [hCCinv]; simp [Matrix.mul_assoc]
  have htr : Matrix.trace (C⁻¹ * J * C) = 2 := by
    rw [Matrix.trace_mul_cycle, hCCinv, Matrix.one_mul, hJ]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hdet : (C⁻¹ * J * C).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hCinvC,
      Matrix.det_one, one_mul, hJ, Matrix.det_fin_two]
    norm_num
  have hperm_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
    intro σ
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    rcases h2 (σ 0) with h0 | h0
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa using h0
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        simpa using (h2 (σ 1)).resolve_left hne
    · right
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa using h0
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        simpa using (h2 (σ 1)).resolve_right hne
  have hdiag_contra : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      M = C⁻¹ * J * C → M 0 1 = 0 → M 1 0 = 0 → False := by
    intro M hM h01 h10
    have htrM : M 0 0 + M 1 1 = 2 := by
      have := htr
      rw [← hM] at this
      simpa [Matrix.trace, Fin.sum_univ_two] using this
    have hdetM : M 0 0 * M 1 1 = 1 := by
      have := hdet
      rw [← hM, Matrix.det_fin_two, h01, h10] at this
      simpa using this
    have hsq0 : (M 0 0 - 1) ^ 2 = 0 := by linear_combination M 0 0 * htrM - hdetM
    have h00 : M 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have h11 : M 1 1 = 1 := by linear_combination htrM - h00
    have hM1 : M = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    have hJ1 : J = 1 := by
      calc J = 1 * J * 1 := by simp
        _ = (C * C⁻¹) * J * (C * C⁻¹) := by rw [hCCinv]
        _ = C * (C⁻¹ * J * C) * C⁻¹ := by simp [Matrix.mul_assoc]
        _ = C * 1 * C⁻¹ := by rw [← hM, hM1]
        _ = 1 := by simp [hCCinv]
    have h10' := congrFun (congrFun hJ1 0) 1
    rw [hJ] at h10'
    simp at h10'
  have hanti_contra : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      M = C⁻¹ * J * C → M 0 0 = 0 → M 1 1 = 0 → False := by
    intro M hM h00 h11
    have := htr
    rw [← hM] at this
    simp [Matrix.trace, Fin.sum_univ_two, h00, h11] at this
  rcases hperm_cases σ₀ with rfl | rfl <;> rcases hperm_cases σ₁ with rfl | rfl
  · refine hdiag_contra _ hprod ?_ ?_ <;>
      simp [Matrix.mul_apply, Matrix.diagonal, Equiv.Perm.permMatrix, Fin.sum_univ_two]
  · refine hanti_contra _ hprod ?_ ?_ <;>
      simp [Matrix.mul_apply, Matrix.diagonal, Equiv.Perm.permMatrix, Fin.sum_univ_two]
  · refine hanti_contra _ hprod ?_ ?_ <;>
      simp [Matrix.mul_apply, Matrix.diagonal, Equiv.Perm.permMatrix, Fin.sum_univ_two]
  · refine hdiag_contra _ hprod ?_ ?_ <;>
      simp [Matrix.mul_apply, Matrix.diagonal, Equiv.Perm.permMatrix]
