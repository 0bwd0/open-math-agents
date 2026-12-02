import OMAStatements.S_arxiv_2608_14145
import Mathlib

namespace OMA.S_arxiv_2608_14145

open Matrix

private lemma diagonal_inv_eq {h : ℕ} (f : Fin h → ℝ) (hf : ∀ i, f i ≠ 0) :
    (diagonal f)⁻¹ = diagonal (fun i => (f i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hf i]
  · simp [hij]

private lemma Dhalf_inv {h : ℕ} (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    (Dhalf e)⁻¹ = diagonal (fun i => (Real.sqrt (e i))⁻¹) :=
  diagonal_inv_eq _ (fun i => (Real.sqrt_pos.mpr (he i)).ne')

private lemma isUnit_Dhalf {h : ℕ} (e : Fin h → ℝ) (he : ∀ i, 0 < e i) :
    IsUnit (Dhalf e) := by
  rw [Matrix.isUnit_iff_isUnit_det, Dhalf, det_diagonal]
  rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact (Real.sqrt_pos.mpr (he i)).ne'

private lemma S_apply {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ)
    (he : ∀ i, 0 < e i) (i j : Fin h) :
    S M e i j = (Real.sqrt (e i))⁻¹ * M i j * Real.sqrt (e j) := by
  unfold S
  rw [Dhalf_inv e he, Dhalf, mul_diagonal, diagonal_mul]

private lemma S_symm_iff_mestre {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ)
    (he : ∀ i, 0 < e i) :
    (S M e)ᵀ = S M e ↔ Mestre M e := by
  constructor
  · intro hsym i j
    have hij := congr_fun (congr_fun hsym j) i
    simp only [transpose_apply, S_apply M e he] at hij
    have hsi : 0 < Real.sqrt (e i) := Real.sqrt_pos.mpr (he i)
    have hsj : 0 < Real.sqrt (e j) := Real.sqrt_pos.mpr (he j)
    have hmul := congrArg (fun x => Real.sqrt (e i) * Real.sqrt (e j) * x) hij
    have hsqi : Real.sqrt (e i) * Real.sqrt (e i) = e i := Real.mul_self_sqrt (he i).le
    have hsqj : Real.sqrt (e j) * Real.sqrt (e j) = e j := Real.mul_self_sqrt (he j).le
    have hL : Real.sqrt (e i) * Real.sqrt (e j) * ((Real.sqrt (e i))⁻¹ * M i j * Real.sqrt (e j)) =
        e j * M i j := by
      have h1 : Real.sqrt (e i) * (Real.sqrt (e i))⁻¹ = 1 := mul_inv_cancel₀ hsi.ne'
      calc Real.sqrt (e i) * Real.sqrt (e j) * ((Real.sqrt (e i))⁻¹ * M i j * Real.sqrt (e j))
          = (Real.sqrt (e i) * (Real.sqrt (e i))⁻¹) * (Real.sqrt (e j) * Real.sqrt (e j)) * M i j := by ring
        _ = 1 * e j * M i j := by rw [h1, hsqj]
        _ = e j * M i j := by ring
    have hR : Real.sqrt (e i) * Real.sqrt (e j) * ((Real.sqrt (e j))⁻¹ * M j i * Real.sqrt (e i)) =
        e i * M j i := by
      have h1 : Real.sqrt (e j) * (Real.sqrt (e j))⁻¹ = 1 := mul_inv_cancel₀ hsj.ne'
      calc Real.sqrt (e i) * Real.sqrt (e j) * ((Real.sqrt (e j))⁻¹ * M j i * Real.sqrt (e i))
          = (Real.sqrt (e j) * (Real.sqrt (e j))⁻¹) * (Real.sqrt (e i) * Real.sqrt (e i)) * M j i := by ring
        _ = 1 * e i * M j i := by rw [h1, hsqi]
        _ = e i * M j i := by ring
    rw [hL, hR] at hmul
    exact hmul
  · intro hm
    ext i j
    simp only [transpose_apply, S_apply M e he]
    have hsi : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.mpr (he i)).ne'
    have hsj : Real.sqrt (e j) ≠ 0 := (Real.sqrt_pos.mpr (he j)).ne'
    have hsqi : Real.sqrt (e i) ^ 2 = e i := Real.sq_sqrt (he i).le
    have hsqj : Real.sqrt (e j) ^ 2 = e j := Real.sq_sqrt (he j).le
    have hij := hm i j
    field_simp [hsi, hsj]
    rw [hsqi, hsqj]
    linarith

private lemma selfAdj_iff_mestre {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ)
    (he : ∀ i, 0 < e i) :
    SelfAdj M e ↔ Mestre M e := by
  constructor
  · intro hsa i j
    have h1 := hsa (Pi.single (M := fun _ : Fin h => ℝ) j (1 : ℝ))
      (Pi.single (M := fun _ : Fin h => ℝ) i (1 : ℝ))
    simp only [ip, mulVec, dotProduct] at h1
    have hL : ∑ k : Fin h,
        (∑ l : Fin h, M k l * Pi.single (M := fun _ : Fin h => ℝ) j (1 : ℝ) l) *
          Pi.single (M := fun _ : Fin h => ℝ) i (1 : ℝ) k / e k = M i j / e i := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_apply]
      · intro k _ hki; simp [Pi.single_apply, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hR : ∑ k : Fin h,
        Pi.single (M := fun _ : Fin h => ℝ) j (1 : ℝ) k *
          (∑ l : Fin h, M k l * Pi.single (M := fun _ : Fin h => ℝ) i (1 : ℝ) l) / e k = M j i / e j := by
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_apply]
      · intro k _ hkj; simp [Pi.single_apply, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hL, hR] at h1
    have hei : e i ≠ 0 := (he i).ne'
    have hej : e j ≠ 0 := (he j).ne'
    field_simp [hei, hej] at h1
    linarith
  · intro hm u v
    unfold ip
    simp only [mulVec, dotProduct]
    calc ∑ i : Fin h, (∑ j : Fin h, M i j * u j) * v i / e i
        = ∑ i : Fin h, ∑ j : Fin h, M i j * u j * v i / e i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_div]
      _ = ∑ j : Fin h, ∑ i : Fin h, M i j * u j * v i / e i := Finset.sum_comm
      _ = ∑ j : Fin h, ∑ i : Fin h, u j * (M j i * v i) / e j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hei : e i ≠ 0 := (he i).ne'
          have hej : e j ≠ 0 := (he j).ne'
          have hij := hm i j
          field_simp [hei, hej]
          linear_combination u j * v i * hij
      _ = ∑ j : Fin h, u j * (∑ i : Fin h, M j i * v i) / e j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]

private lemma main_proof : ∀ (h : ℕ) (M : Matrix (Fin h) (Fin h) ℝ) (e : Fin h → ℝ), (∀ i, 0 < e i) →
    (Mestre M e →
      (S M e)ᵀ = S M e ∧
      Mᵀ = (diagonal e)⁻¹ * M * diagonal e ∧
      (M.charpoly = (S M e).charpoly ∧
        ∃ P : Matrix (Fin h) (Fin h) ℝ, IsUnit P ∧ ∃ d : Fin h → ℝ, M = P * diagonal d * P⁻¹) ∧
      SelfAdj M e ∧
      (∀ i j, (0 < S M e i j ↔ 0 < M i j) ∧ (0 < M i j ↔ 0 < M j i))) ∧
    ((S M e)ᵀ = S M e ↔ Mestre M e) ∧
    (SelfAdj M e ↔ Mestre M e) := by
  intro h M e he
  have hS_iff := S_symm_iff_mestre M e he
  have hSA_iff := selfAdj_iff_mestre M e he
  refine ⟨?_, hS_iff, hSA_iff⟩
  intro hm
  have hS_symm : (S M e)ᵀ = S M e := hS_iff.mpr hm
  have hD_unit : IsUnit (Dhalf e) := isUnit_Dhalf e he
  have hD_mul_inv : Dhalf e * (Dhalf e)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Dhalf e) (Matrix.isUnit_iff_isUnit_det _ |>.mp hD_unit)
  have hD_inv_mul : (Dhalf e)⁻¹ * Dhalf e = 1 :=
    Matrix.nonsing_inv_mul (Dhalf e) (Matrix.isUnit_iff_isUnit_det _ |>.mp hD_unit)
  refine ⟨hS_symm, ?_, ⟨?_, ?_⟩, hSA_iff.mpr hm, ?_⟩
  · rw [diagonal_inv_eq e (fun i => (he i).ne')]
    ext i j
    simp only [transpose_apply, diagonal_mul, mul_diagonal]
    have hei : e i ≠ 0 := (he i).ne'
    have hij := hm i j
    field_simp [hei]
    linarith
  · unfold S
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hD_mul_inv, Matrix.one_mul]
  · have hS_herm : (S M e).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS_symm
    let U : Matrix (Fin h) (Fin h) ℝ := hS_herm.eigenvectorUnitary
    have hU_mul_star : U * star U = 1 := by
      exact_mod_cast Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
    have hU_star_mul : star U * U = 1 := by
      exact_mod_cast Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    have hU_unit : IsUnit U := by
      exact isUnit_iff_exists_inv.mpr ⟨star U, hU_mul_star⟩
    let P : Matrix (Fin h) (Fin h) ℝ := Dhalf e * U
    have hP_unit : IsUnit P := hD_unit.mul hU_unit
    have hP_inv : P⁻¹ = star U * (Dhalf e)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      calc P * (star U * (Dhalf e)⁻¹)
          = Dhalf e * (U * star U) * (Dhalf e)⁻¹ := by simp only [P, Matrix.mul_assoc]
        _ = Dhalf e * 1 * (Dhalf e)⁻¹ := by rw [hU_mul_star]
        _ = 1 := by rw [Matrix.mul_one, hD_mul_inv]
    refine ⟨P, hP_unit, hS_herm.eigenvalues, ?_⟩
    have hspec : S M e = U * diagonal hS_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hS_herm.spectral_theorem
    have hM : M = Dhalf e * S M e * (Dhalf e)⁻¹ := by
      unfold S
      calc M = 1 * M * 1 := by simp
        _ = (Dhalf e * (Dhalf e)⁻¹) * M * (Dhalf e * (Dhalf e)⁻¹) := by rw [hD_mul_inv]
        _ = Dhalf e * ((Dhalf e)⁻¹ * M * Dhalf e) * (Dhalf e)⁻¹ := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hM, hspec]
    rw [hP_inv]
    simp only [P, Matrix.mul_assoc]
  · intro i j
    have hsi : 0 < Real.sqrt (e i) := Real.sqrt_pos.mpr (he i)
    have hsj : 0 < Real.sqrt (e j) := Real.sqrt_pos.mpr (he j)
    constructor
    · rw [S_apply M e he i j]
      have hfac : 0 < (Real.sqrt (e i))⁻¹ * Real.sqrt (e j) := by positivity
      have hrew : (Real.sqrt (e i))⁻¹ * M i j * Real.sqrt (e j) =
          ((Real.sqrt (e i))⁻¹ * Real.sqrt (e j)) * M i j := by ring
      rw [hrew]
      exact mul_pos_iff_of_pos_left hfac
    · have hij := hm i j
      constructor
      · intro hMij
        have hpos : 0 < e j * M i j := mul_pos (he j) hMij
        rw [hij] at hpos
        exact pos_of_mul_pos_right hpos (he i).le
      · intro hMji
        have hpos : 0 < e i * M j i := mul_pos (he i) hMji
        rw [← hij] at hpos
        exact pos_of_mul_pos_right hpos (he j).le

end OMA.S_arxiv_2608_14145

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14145.main := OMA.S_arxiv_2608_14145.main_proof
