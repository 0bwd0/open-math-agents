import OMAStatements.S_mo_312841
import Mathlib

open scoped MatrixOrder ComplexOrder

namespace W208

abbrev Mt (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma pd_iff {n : ℕ} (X : Mt n) : X.PosDef ↔ (0 ≤ X ∧ IsUnit X) := by
  constructor
  · intro h
    exact ⟨h.posSemidef.nonneg, h.isUnit⟩
  · intro h
    exact (Matrix.nonneg_iff_posSemidef.mp h.1).posDef_iff_isUnit.mpr h.2

lemma inv_r {n : ℕ} (X : Mt n) (h : IsUnit X) : X * X⁻¹ = 1 :=
  Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp h)

lemma inv_l {n : ℕ} (X : Mt n) (h : IsUnit X) : X⁻¹ * X = 1 :=
  Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det X).mp h)

lemma unit_inv {n : ℕ} (X : Mt n) (h : IsUnit X) : IsUnit X⁻¹ :=
  IsUnit.of_mul_eq_one _ (inv_l X h)

lemma star_inv {n : ℕ} (X : Mt n) (h : 0 ≤ X) : star X⁻¹ = X⁻¹ := by
  have hs : star X = X := (IsSelfAdjoint.of_nonneg h)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    ← Matrix.star_eq_conjTranspose, hs]

lemma unit_of_sq {n : ℕ} (S A : Mt n) (h : S * S = A) (hA : IsUnit A) : IsUnit S := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
  rw [← h, Matrix.det_mul] at hA
  exact isUnit_of_mul_isUnit_left hA

lemma alg1 {n : ℕ} (S Si T B : Mt n) (h1 : S * Si = 1) (h2 : Si * S = 1)
    (hT : T * T = Si * B * Si) : (S * T * S) * (Si * Si) * (S * T * S) = B := by
  calc (S * T * S) * (Si * Si) * (S * T * S)
      = S * T * (S * Si) * (Si * S) * T * S := by simp only [mul_assoc]
    _ = S * (T * T) * S := by rw [h1, h2]; simp only [mul_assoc, mul_one]
    _ = (S * Si) * B * (Si * S) := by rw [hT]; simp only [mul_assoc]
    _ = B := by rw [h1, h2]; simp

lemma alg2 {n : ℕ} (S Si X B : Mt n) (h1 : S * Si = 1) (h2 : Si * S = 1)
    (hX : X * (Si * Si) * X = B) :
    (Si * X * Si) * (Si * X * Si) = Si * B * Si := by
  rw [← hX]; simp only [mul_assoc]

lemma alg3 {n : ℕ} (S Si X : Mt n) (h1 : S * Si = 1) (h2 : Si * S = 1) :
    S * (Si * X * Si) * S = X := by
  calc S * (Si * X * Si) * S = (S * Si) * X * (Si * S) := by simp only [mul_assoc]
    _ = X := by rw [h1, h2]; simp

lemma alg4 {n : ℕ} (X Xi A Ai : Mt n) (_h1 : X * Xi = 1) (h2 : Xi * X = 1)
    (h3 : A * Ai = 1) (_h4 : Ai * A = 1) : Xi * A * Xi * (X * Ai * X) = 1 := by
  calc Xi * A * Xi * (X * Ai * X) = Xi * (A * ((Xi * X) * Ai)) * X := by simp only [mul_assoc]
    _ = 1 := by rw [h2, one_mul, h3, mul_one, h2]

lemma alg5 {n : ℕ} (X Xi A Ai B : Mt n) (h1 : X * Xi = 1) (_h2 : Xi * X = 1)
    (_h3 : A * Ai = 1) (h4 : Ai * A = 1) (h : Xi * A * Xi * B = 1) : X * Ai * X = B := by
  calc X * Ai * X = X * Ai * X * (Xi * A * Xi * B) := by rw [h, mul_one]
    _ = X * (Ai * ((X * Xi) * A)) * Xi * B := by simp only [mul_assoc]
    _ = B := by rw [h1, one_mul, h4, mul_one, h1, one_mul]

end W208

open W208 in
theorem OMA.solution : type_of% @OMA.S_mo_312841.main := by
  intro n A B hA hB
  obtain ⟨hA0, hAu⟩ := (pd_iff A).mp hA
  obtain ⟨hB0, hBu⟩ := (pd_iff B).mp hB
  have hS0 : (0 : Mt n) ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA0
  have hSu : IsUnit (CFC.sqrt A) := unit_of_sq _ _ hSS hAu
  have h1 := inv_r _ hSu
  have h2 := inv_l _ hSu
  have hSiu := unit_inv _ hSu
  have hSis := star_inv _ hS0
  have hSs : star (CFC.sqrt A) = CFC.sqrt A := IsSelfAdjoint.of_nonneg hS0
  have hC0 : (0 : Mt n) ≤ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
    have := star_left_conjugate_nonneg hB0 (CFC.sqrt A)⁻¹
    rwa [hSis] at this
  have hCu : IsUnit ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := (hSiu.mul hBu).mul hSiu
  have hT0 : (0 : Mt n) ≤ CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := CFC.sqrt_nonneg _
  have hTT := CFC.sqrt_mul_sqrt_self ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) hC0
  have hTu := unit_of_sq _ _ hTT hCu
  have hAi : A⁻¹ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ := by
    conv_lhs => rw [← hSS]
    rw [Matrix.mul_inv_rev]
  have hG0 : (0 : Mt n) ≤ OMA.S_mo_312841.geomMean A B := by
    have := star_left_conjugate_nonneg hT0 (CFC.sqrt A)
    rwa [hSs] at this
  have hGu : IsUnit (OMA.S_mo_312841.geomMean A B) := (hSu.mul hTu).mul hSu
  refine ⟨(pd_iff _).mpr ⟨hG0, hGu⟩, ?_, ?_, ?_⟩
  · rw [hAi]
    exact alg1 _ _ _ _ h1 h2 hTT
  · intro X hX hXB
    obtain ⟨hX0, hXu⟩ := (pd_iff X).mp hX
    rw [hAi] at hXB
    have hY0 : (0 : Mt n) ≤ (CFC.sqrt A)⁻¹ * X * (CFC.sqrt A)⁻¹ := by
      have := star_left_conjugate_nonneg hX0 (CFC.sqrt A)⁻¹
      rwa [hSis] at this
    have hu := CFC.sqrt_unique (alg2 _ _ _ _ h1 h2 hXB) hY0
    unfold OMA.S_mo_312841.geomMean
    rw [hu]
    exact (alg3 _ _ _ h1 h2).symm
  · intro X hX
    obtain ⟨hX0, hXu⟩ := (pd_iff X).mp hX
    constructor
    · intro h
      rw [← h]
      exact alg4 _ _ _ _ (inv_r _ hXu) (inv_l _ hXu) (inv_r _ hAu) (inv_l _ hAu)
    · intro h
      exact alg5 _ _ _ _ _ (inv_r _ hXu) (inv_l _ hXu) (inv_r _ hAu) (inv_l _ hAu) h
